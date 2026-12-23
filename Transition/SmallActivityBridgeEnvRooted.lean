import Mathlib.Topology.MetricSpace.HausdorffDistance
import Transition.SmallActivityBridgeEnvSymmetry
import Transition.SmallActivityBridgeSpectral
import Mathlib.MeasureTheory.Function.ContinuousMapDense
namespace Transition.Table.Env
noncomputable section
open Classical Finset Filter MeasureTheory P8Hardcore
open scoped Topology InnerProductSpace BoundedContinuousFunction
set_option maxHeartbeats 1000000
variable {V Ω X : Type} [MeasurableSpace Ω] [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
  {ρ : Measure Ω} {ξ : Measure X} [IsProbabilityMeasure ρ] [IsProbabilityMeasure ξ]
  {d : ℕ} {N : V → Fin d → V} {o : V} {Z : V → Ω → X}
  {n : ℕ → ℕ} {G : ∀ k, Graph (n k)} {x : ∀ k, Fin (n k) → X} {C : ℝ}

/-- Each observation is a rooted marked graph, taken up to rooted isomorphism.
Only the vertex marginal and the oriented edge distribution are needed. -/
structure RootedLimit (N : V → Fin d → V) (o : V) (ρ : Measure Ω) (ξ : Measure X)
    (Z : V → Ω → X) (G : ∀ k, Graph (n k)) (x : ∀ k, Fin (n k) → X) : Prop where
  reRoot : ∀ i, MeasurePreserving (Z i) ρ ξ
  node : ∀ f : X →ᵇ ℝ,
    Tendsto (fun k => (∑ i, (f (x k i))^2)/(n k:ℝ)) atTop
      (𝓝 (∫ w, (f (Z o w))^2 ∂ρ))
  edge : ∀ f : X →ᵇ ℝ,
    Tendsto (fun k => (∑ i, ∑ j, f (x k i)*adjacencyEntry (G k) i j*f (x k j))/(n k:ℝ))
      atTop (𝓝 (∑ j, ∫ w, f (Z o w) * f (Z (N o j) w) ∂ρ))

theorem RootedLimit.continuous_lower (h : RootedLimit N o ρ ξ Z G x)
    (hG : ∀ᶠ k in atTop, Lower (G k) C) (f : X →ᵇ ℝ) :
    -(C * ∫ w, (f (Z o w))^2 ∂ρ) ≤ ∑ j, ∫ w, f (Z o w) * f (Z (N o j) w) ∂ρ := by
  refine le_of_tendsto_of_tendsto (((h.node f).const_mul C).neg) (h.edge f) ?_
  filter_upwards [hG] with k hk
  rw [← mul_div_assoc,← neg_div]
  exact div_le_div_of_nonneg_right (hk fun i => f (x k i)) (Nat.cast_nonneg _)

theorem reroot_inner (h : ∀ i, MeasurePreserving (Z i) ρ ξ)
    {a : Lp ℝ 2 ξ} {f : X → ℝ} (ha : a =ᵐ[ξ] f) (i j : V) :
    ⟪Lp.compMeasurePreserving (Z i) (h i) a,Lp.compMeasurePreserving (Z j) (h j) a⟫_ℝ =
      ∫ w, f (Z i w)*f (Z j w) ∂ρ := by
  have he (v : V) := (Lp.coeFn_compMeasurePreserving a (h v)).trans
    ((h v).quasiMeasurePreserving.ae_eq ha)
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [he i,he j] with w hi hj
  rw [hi,hj,RCLike.inner_apply']
  rfl

theorem RootedLimit.lower (h : RootedLimit N o ρ ξ Z G x)
    (hG : ∀ᶠ k in atTop, Lower (G k) C) {f : X → ℝ} (hf : MemLp f 2 ξ) :
    -(C * ∫ w, (f (Z o w))^2 ∂ρ) ≤ ∑ j, ∫ w, f (Z o w) * f (Z (N o j) w) ∂ρ := by
  let R (i : V) : Lp ℝ 2 ξ → Lp ℝ 2 ρ := Lp.compMeasurePreserving (Z i) (h.reRoot i)
  let S := {a : Lp ℝ 2 ξ | -(C * ⟪R o a,R o a⟫_ℝ) ≤ ∑ j, ⟪R o a,R (N o j) a⟫_ℝ}
  have hc (i : V) : Continuous (R i) := (Lp.isometry_compMeasurePreserving (h.reRoot i)).continuous
  have hs : IsClosed S := isClosed_le ((continuous_const.mul ((hc o).inner (hc o))).neg)
    (continuous_finset_sum _ fun j _ => (hc o).inner (hc _))
  have he (a : Lp ℝ 2 ξ) (g : X → ℝ) (ha : a =ᵐ[ξ] g) :
      a ∈ S ↔ -(C * ∫ w, (g (Z o w))^2 ∂ρ) ≤ ∑ j, ∫ w, g (Z o w) * g (Z (N o j) w) ∂ρ := by
    simp only [S,R,Set.mem_setOf_eq,reroot_inner h.reRoot ha,sq]
  apply (he _ _ hf.coeFn_toLp).mp
  haveI : NormalSpace X := by
    constructor
    intro s t hs ht hst
    refine ⟨{x | EMetric.infEdist x s < EMetric.infEdist x t},
      {x | EMetric.infEdist x t < EMetric.infEdist x s},
      isOpen_lt EMetric.continuous_infEdist EMetric.continuous_infEdist,
      isOpen_lt EMetric.continuous_infEdist EMetric.continuous_infEdist,?_,?_,
      Set.disjoint_left.mpr fun y h k => lt_asymm
        (show EMetric.infEdist y s < EMetric.infEdist y t from h)
        (show EMetric.infEdist y t < EMetric.infEdist y s from k)⟩
    · intro y hy
      simp only [Set.mem_setOf_eq,EMetric.infEdist_zero_of_mem hy,pos_iff_ne_zero]
      exact fun hz => Set.disjoint_left.mp hst hy ((EMetric.mem_iff_infEdist_zero_of_closed ht).mpr hz)
    · intro y hy
      simp only [Set.mem_setOf_eq,EMetric.infEdist_zero_of_mem hy,pos_iff_ne_zero]
      exact fun hz => Set.disjoint_left.mp hst.symm hy ((EMetric.mem_iff_infEdist_zero_of_closed hs).mpr hz)
  have hd : DenseRange (BoundedContinuousFunction.toLp 2 ξ ℝ :
      (X →ᵇ ℝ) →L[ℝ] Lp ℝ 2 ξ) :=
    BoundedContinuousFunction.toLp_denseRange (E:=ℝ) (μ:=ξ) (𝕜:=ℝ) (p:=2) (by norm_num)
  refine closure_minimal ?_ hs (hd _)
  rintro a ⟨g,rfl⟩
  exact (he _ _ (BoundedContinuousFunction.coeFn_toLp 2 ξ ℝ g)).mpr (h.continuous_lower hG g)
theorem RootedLimit.operator_norm (h : RootedLimit N o ρ ξ Z G x) (f : Lp ℝ 2 ξ) :
    ‖∑ j, Lp.compMeasurePreserving (Z (N o j)) (h.reRoot (N o j)) f‖ ≤ (d:ℝ)*‖f‖ := by
  refine le_trans (norm_sum_le _ _) ?_
  simp [Lp.norm_compMeasurePreserving]

theorem RootedLimit.adjacency {T : SimpleGraph V} {τ : (T ≃g T) → X → X}
    {Y : V → X → X} (h : RootedLimit N o ξ ξ Y G x)
    (hG : ∀ᶠ k in atTop, Lower (G k) (3*Real.sqrt d))
    (ho : Y o = id) (hr : ∀ j, ∃ e : T ≃g T, e (N o j) = o ∧ Y (N o j) = τ e) :
    Adjacency ξ τ N o := by
  intro m _ hm he
  have hl := h.lower hG (hm o)
  rw [ho] at hl
  refine hl.trans (le_of_eq (sum_congr rfl fun j _ => ?_))
  obtain ⟨e,h₁,h₂⟩ := hr j
  have he' := he e (N o j)
  rw [h₁] at he'
  apply integral_congr_ae
  filter_upwards [he'] with w hw
  simp only [h₂,hw,id_eq]

end
end Transition.Table.Env
#print axioms Transition.Table.Env.RootedLimit.lower
#print axioms Transition.Table.Env.RootedLimit.operator_norm
#print axioms Transition.Table.Env.RootedLimit.adjacency