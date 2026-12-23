import Transition.BranchHeapSum
namespace Transition.BranchHeap
open Classical MeasureTheory BranchCube BranchFiltration Finset Function Real
open scoped ENNReal
noncomputable section
set_option maxHeartbeats 1000000
set_option linter.unusedSectionVars false

variable {Ω : Type} [m : MeasurableSpace Ω] {b : ℕ} {l q : ℝ}
  {spin : Ω → ℕ → Bool} {T : ℕ → Ω → Ω} {M : Labels Ω} {μ : Measure Ω}
  [IsFiniteMeasure μ] {S : Set Ω} {f : Ω → ℝ}

open Filter
open scoped Topology

def birth (μ : Measure Ω) (spin : Ω → ℕ → Bool) (T : ℕ → Ω → Ω) (f : Ω → ℝ) (v : ℕ) :=
  ∫⁻ x in occupied spin v, ENNReal.ofReal ((f x - f (T v x))^2) ∂μ

theorem V_zero (b : ℕ) (h₀ : (∫ x, f x ∂μ) = 0) :
    V b μ spin f 0 = 0 := by
  have h (p : History b 0) : historyAtom (past b spin 0) p = Set.univ :=
    Set.eq_univ_iff_forall.mpr fun _ => Subsingleton.elim _ _
  simp [V,historyMean,h,h₀]

theorem Law.V_cost (H : Law b l q μ M spin T) (hS : MeasurableSet[M.sets] S)
    (hf : Measurable f) (hf₂ : MemLp f 2 μ)
    (hb : 128*exp 32 ≤ (b:ℝ)) (hl : 0 ≤ l) (hu : l ≤ 2)
    (hq : 0 < q) (hq' : q < 1) (he : l*(1-q)^(b+1) = q)
    (hc : (∫ x in S, f x ∂μ) = 0) (n : ℕ) :
    ENNReal.ofReal (V b (μ.restrict S) spin f n) ≤ 4*dirichlet (μ.restrict S) spin T f := by
  let g := birth (μ.restrict S) spin T f
  change _ ≤ 4*∑' v, g v
  by_cases ht : (∑' v, g v) = ∞
  · rw [ht,ENNReal.mul_top (by norm_num)]
    exact le_top
  have ht' (v : ℕ) : g v ≠ ∞ := ne_top_of_le_ne_top ht (ENNReal.le_tsum v)
  have hD : D (μ.restrict S) spin T f = fun v => (g v).toReal := by
    funext v
    exact integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall fun x =>
      sq_nonneg (f x-f (T v x))) ((hf.sub (hf.comp (H.toggle v))).pow_const 2).aestronglyMeasurable
  have hs : Summable (D (μ.restrict S) spin T f) := hD.symm ▸ ENNReal.summable_toReal ht
  have h := H.V_estimate hS hf hf₂ hb hl hu hq hq' he hs n
  rw [V_zero b hc,sub_zero,hD,← ENNReal.tsum_toReal_eq ht'] at h
  refine (ENNReal.ofReal_le_ofReal h).trans_eq ?_
  rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_toReal ht]
  norm_num

theorem integral_square_finite {K : Type} [Fintype K] [MeasurableSpace K]
    [MeasurableSingletonClass K] {obs : Ω → K} (ho : Measurable obs) (g : K → ℝ) :
    (∫⁻ x, ENNReal.ofReal ((g (obs x))^2) ∂μ) =
      ENNReal.ofReal (∑ i, μ.real (historyAtom obs i)*(g i)^2) := by
  have hh : Integrable (fun x => (g (obs x))^2) μ := by
    simpa only [mul_one] using finite_integrable _ ho (integrable_const (μ:=μ) (1:ℝ))
      (fun i => (g i)^2)
  rw [← ofReal_integral_eq_lintegral_ofReal hh (Filter.Eventually.of_forall fun x => sq_nonneg _)]
  exact congrArg ENNReal.ofReal (integral_finite_observation _ ho (fun i => (g i)^2))

theorem split_cost {K : Type} [Fintype K] [MeasurableSpace K] [MeasurableSingletonClass K]
    (L : Ω → K) (hL : Measurable L) (hs : Measurable spin) :
    (∑ i, dirichlet (μ.restrict (historyAtom L i)) spin T f) = dirichlet μ spin T f := by
  unfold dirichlet
  rw [← tsum_fintype,ENNReal.tsum_comm]
  apply tsum_congr
  intro v
  rw [tsum_fintype]
  have hmeas (i : K) : MeasurableSet (historyAtom L i) := hL (measurableSet_singleton _)
  have hd : Set.PairwiseDisjoint (↑(univ : Finset K)) (historyAtom L) := by
    intro i _ j _ hij
    refine Set.disjoint_left.mpr fun x hx hy => ?_
    exact hij ((show L x = i from hx).symm.trans hy)
  have he : (⋃ i ∈ (univ : Finset K), historyAtom L i) = Set.univ := by
    ext x; simp [historyAtom]
  have hz := lintegral_biUnion_finset (μ:=μ.restrict {x | spin x v = true})
    hd (fun i _ => hmeas i) (fun x => ENNReal.ofReal ((f x-f (T v x))^2))
  rw [he,Measure.restrict_univ] at hz
  refine Eq.trans ?_ hz.symm
  exact sum_congr rfl fun i _ => congrArg
    (fun ν => ∫⁻ x, ENNReal.ofReal ((f x-f (T v x))^2) ∂ν)
      (Measure.restrict_comm (show MeasurableSet {x | spin x v = true} from meas_occ hs v))

end
end Transition.BranchHeap
#print axioms Transition.BranchHeap.Law.V_cost
