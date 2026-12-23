import Transition.SmallActivityBridgeWeak
namespace Transition.Table
noncomputable section
open Classical P8Hardcore Finset Filter
open scoped Topology
set_option maxHeartbeats 1000000
variable {V : Type} {B : ℝ}
open MeasureTheory Band

theorem normalize_test [Countable V] {f : (V → Bool) → ℝ} (hf : Continuous f) :
    ∃ (g : (V → Bool) → ℝ) (a b : ℝ), Continuous g ∧ (∀ x, 0 ≤ g x ∧ g x ≤ 1) ∧
    ∀ μ : Measure (V → Bool), IsProbabilityMeasure μ →
    (∫ x, f x ∂μ) = a*(∫ x, g x ∂μ) + b := by
  obtain ⟨C,hC⟩ := isCompact_univ.exists_bound_of_continuousOn hf.continuousOn
  let D := |C|+1
  have hd : 0 < D := by unfold D;positivity
  let g := fun x => (f x+D)/(2*D)
  have hg : Continuous g := (hf.add continuous_const).div_const _
  have hb (x) : 0 ≤ g x ∧ g x ≤ 1 := by
    have h : |f x| ≤ D := by
      rw [← Real.norm_eq_abs]
      exact (hC x (Set.mem_univ _)).trans ((le_abs_self C).trans
        (le_add_of_nonneg_right zero_le_one))
    obtain ⟨h₁,h₂⟩ := abs_le.mp h
    exact ⟨div_nonneg (by linarith) (by positivity),(div_le_one (by positivity)).mpr
      (by linarith)⟩
  refine ⟨g,2*D,-D,hg,hb,?_⟩
  intro μ hμ
  letI := hμ
  have hi : Integrable g μ := by
    apply (integrable_const (μ:=μ) (1:ℝ)).mono' hg.measurable.aestronglyMeasurable
    exact Eventually.of_forall fun x => by
      rw [Real.norm_eq_abs,abs_of_nonneg (hb x).1];exact (hb x).2
  have he : f = fun x => 2*D*g x + (-D) := by
    funext x
    unfold g
    field_simp
  conv_lhs => rw [he, integral_add (hi.const_mul _) (integrable_const _),integral_const_mul,
    integral_const,measureReal_univ_eq_one,one_smul]

theorem weak_code_subseq [Countable V] (μ : ℕ → Measure (V → Bool))
    (hμ : ∀ i, IsProbabilityMeasure (μ i)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ ν : Measure (V → Bool), IsProbabilityMeasure ν ∧
    ∀ f : (V → Bool) → ℝ, Continuous f →
      Tendsto (fun i => ∫ x, f x ∂μ (φ i)) atTop (𝓝 (∫ x, f x ∂ν)) := by
  obtain ⟨φ,hφ,ν,hν,hlim⟩ := Empirical.spin_cylinder_subsequence μ hμ
  letI := hν
  refine ⟨φ,hφ,ν,hν,?_⟩
  intro F hF
  obtain ⟨f,a,b,hf,hb,heq⟩ := normalize_test hF
  rw [heq ν hν]
  have ht : Tendsto (fun i => ∫ x, f x ∂μ (φ i)) atTop (𝓝 (∫ x, f x ∂ν)) := by
    refine Metric.tendsto_nhds.mpr fun ε he => ?_
    obtain ⟨S,g,hg,ha⟩ := continuous_spin_approx hf hb (show 0 < ε/3 by positivity)
    let m (ρ : Measure (V → Bool)) := fun x => (ρ {ω | readSpin S ω = x}).toReal
    have hv := close_spin_integral ν id measurable_id hf hb hg ha
    have ht : Tendsto (fun i => mean (m (μ (φ i))) g) atTop (𝓝 (mean (m ν) g)) :=
      tendsto_finset_sum _ fun x _ => (hlim S x).mul_const (g x)
    filter_upwards [(Metric.tendsto_nhds.mp ht) (ε/3) (by positivity)] with i hi
    letI := hμ (φ i)
    have hu := close_spin_integral (μ (φ i)) id measurable_id hf hb hg ha
    change |(∫ x, f x ∂ν) - mean (m ν) g| ≤ ε/3 at hv
    change |(∫ x, f x ∂μ (φ i)) - mean (m (μ (φ i))) g| ≤ ε/3 at hu
    rw [Real.dist_eq] at hi ⊢
    rw [abs_lt] at hi ⊢
    rw [abs_le] at hu hv
    constructor <;> linarith only [hi.1,hi.2,hu.1,hu.2,hv.1,hv.2]
  exact ((ht.const_mul a).add_const b).congr fun i => (heq _ (hμ (φ i))).symm

end
end Transition.Table
#print axioms Transition.Table.weak_code_subseq