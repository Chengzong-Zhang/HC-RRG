import HC_RRGResponseForms
import Mathlib.Combinatorics.SimpleGraph.Path
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.Order.Compact
import Mathlib.Tactic.FunProp

namespace HC_RRG.Response

open Classical Finset Set

noncomputable section

variable {V : Type} [Fintype V] [LinearOrder V]

/-- The unique increasing orientation counts each undirected edge once. -/
abbrev EdgeIndex (G : SimpleGraph V) := {e : V × V // G.Adj e.1 e.2 ∧ e.1 < e.2}

def Nonconstant (f : V → ℝ) : Prop := ∃ x y, f x ≠ f y

omit [LinearOrder V] in
theorem spread_pos {m f : V → ℝ} (hm : ∀ i, 0 < m i) (hf : Nonconstant f) :
    0 < spread m f := by
  obtain ⟨x, y, hxy⟩ := hf
  have hsome : ∃ i, f i ≠ center m f := by
    by_cases hx : f x = center m f
    · exact ⟨y, fun hy => hxy (hx.trans hy.symm)⟩
    · exact ⟨x, hx⟩
  obtain ⟨i, hi⟩ := hsome
  exact sum_pos' (fun j _ => mul_nonneg (hm j).le (sq_nonneg _))
    ⟨i, mem_univ _, mul_pos (hm i) (sq_pos_of_ne_zero (sub_ne_zero.mpr hi))⟩

theorem energy_pos {G : SimpleGraph V} (hG : G.Connected) {c : EdgeIndex G → ℝ}
    (hc : ∀ e, 0 < c e) {f : V → ℝ} (hf : Nonconstant f) :
    0 < energy Subtype.val c f := by
  obtain ⟨x, y, hxy⟩ := hf
  have hsome : ∃ e : EdgeIndex G, f e.val.1 ≠ f e.val.2 := by
    by_contra! h
    have hAdj {i j : V} (hij : G.Adj i j) : f i = f j := by
      rcases lt_or_gt_of_ne hij.ne with hij' | hji'
      · exact h ⟨(i, j), hij, hij'⟩
      · exact (h ⟨(j, i), hij.symm, hji'⟩).symm
    obtain ⟨w⟩ := hG x y
    apply hxy
    clear hxy
    induction w with
    | nil => rfl
    | cons hab _ ih => exact (hAdj hab).trans ih
  obtain ⟨e, he⟩ := hsome
  exact sum_pos' (fun j _ => mul_nonneg (hc j).le (sq_nonneg _))
    ⟨e, mem_univ _, mul_pos (hc e) (sq_pos_of_ne_zero (sub_ne_zero.mpr he))⟩

def rayleigh (G : SimpleGraph V) (m : V → ℝ) (c : EdgeIndex G → ℝ) (f : V → ℝ) : ℝ :=
  energy Subtype.val c f / spread m f

theorem center_affine (m f : V → ℝ) (hm : (∑ i, m i) ≠ 0) (a t : ℝ) :
    center m (fun i => t * (f i - a)) = t * (center m f - a) := by
  unfold center
  simp only [mul_left_comm (m _), ← mul_sum, mul_sub, sum_sub_distrib, ← sum_mul]
  field_simp
  ring

theorem rayleigh_affine (G : SimpleGraph V) (m : V → ℝ) (c : EdgeIndex G → ℝ)
    (f : V → ℝ) (hm : (∑ i, m i) ≠ 0) (a t : ℝ) (ht : t ≠ 0) :
    rayleigh G m c (fun i => t * (f i - a)) = rayleigh G m c f := by
  have hs : spread m (fun i => t * (f i - a)) = t ^ 2 * spread m f := by
    unfold spread
    rw [center_affine m f hm a t, mul_sum]
    exact sum_congr rfl fun i _ => by ring
  have he : energy Subtype.val c (fun i => t * (f i - a)) = t ^ 2 * energy Subtype.val c f := by
    unfold energy
    rw [mul_sum]
    exact sum_congr rfl fun e _ => by ring
  rw [rayleigh, hs, he, mul_div_mul_left _ _ (pow_ne_zero _ ht)]
  rfl

def anchoredSphere (o : V) : Set (V → ℝ) :=
  Metric.sphere 0 1 ∩ {f | f o = 0}

omit [LinearOrder V] in
theorem anchoredSphere_compact (o : V) : IsCompact (anchoredSphere o) :=
  (isCompact_sphere _ _).inter_right (isClosed_eq (continuous_apply _) continuous_const)

theorem anchoredSphere_nonconstant (o : V) {f : V → ℝ} (hf : f ∈ anchoredSphere o) :
    Nonconstant f := by
  have hn : ‖f‖ = 1 := by simpa only [Metric.mem_sphere, dist_zero_right] using hf.1
  by_contra he
  unfold Nonconstant at he
  push_neg at he
  have h0 : f = 0 := funext fun x => (he x o).trans hf.2
  simp [h0] at hn

theorem rayleigh_normalize (o : V) {f : V → ℝ} (hf : Nonconstant f) :
    ∃ g ∈ anchoredSphere o, ∀ (G : SimpleGraph V) (m : V → ℝ) (c : EdgeIndex G → ℝ),
      (∑ i, m i) ≠ 0 → rayleigh G m c g = rayleigh G m c f := by
  let v (i : V) := f i - f o
  have hv : v ≠ 0 := by
    intro h
    obtain ⟨i, j, hij⟩ := hf
    apply hij
    have hEq (x : V) : f x = f o := sub_eq_zero.mp (congrFun h x)
    exact (hEq i).trans (hEq j).symm
  have hn : 0 < ‖v‖ := norm_pos_iff.mpr hv
  refine ⟨‖v‖⁻¹ • v, ⟨?_, ?_⟩, ?_⟩
  · rw [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (inv_nonneg.mpr hn.le), inv_mul_cancel₀ hn.ne']
  · change ‖v‖⁻¹ * (f o - f o) = 0
    rw [sub_self, mul_zero]
  · intro G m c hm
    exact rayleigh_affine G m c f hm _ _ (inv_ne_zero hn.ne')

/-- An actual minimum of the Rayleigh quotient on all nonconstant functions.
The compact domain is shared by all parameter values and fixes translations
and scaling independently of the weights. -/
theorem exists_rayleigh_min (G : SimpleGraph V) (hG : G.Connected) [Nontrivial V]
    (m : V → ℝ) (c : EdgeIndex G → ℝ) (hm : ∀ i, 0 < m i) :
    ∃ f : V → ℝ, Nonconstant f ∧
      ∀ g : V → ℝ, Nonconstant g → rayleigh G m c f ≤ rayleigh G m c g := by
  letI : Nonempty V := hG.nonempty
  let o : V := Classical.arbitrary V
  have hM : 0 < ∑ i, m i := sum_pos (fun i _ => hm i) univ_nonempty
  have hs : (anchoredSphere o).Nonempty := by
    obtain ⟨j, hj⟩ := exists_ne o
    let g (i : V) : ℝ := if i = j then 1 else 0
    have hn : Nonconstant g := ⟨j, o, by simp [g, Ne.symm hj]⟩
    obtain ⟨g', hg', _⟩ := rayleigh_normalize o hn
    exact ⟨g', hg'⟩
  have hscont : Continuous (spread m) := by unfold spread center; fun_prop
  have hecont : Continuous (energy Subtype.val c) := by unfold energy; fun_prop
  have hcont : ContinuousOn (rayleigh G m c) (anchoredSphere o) :=
    hecont.continuousOn.div hscont.continuousOn fun f hf =>
      (spread_pos hm (anchoredSphere_nonconstant o hf)).ne'
  obtain ⟨f, hf, hmin⟩ := (anchoredSphere_compact o).exists_isMinOn hs hcont
  refine ⟨f, anchoredSphere_nonconstant o hf, fun g hg => ?_⟩
  obtain ⟨g', hg', hr⟩ := rayleigh_normalize o hg
  rw [← hr G m c hM.ne']
  exact hmin hg'

end
end HC_RRG.Response

#print axioms HC_RRG.Response.exists_rayleigh_min
