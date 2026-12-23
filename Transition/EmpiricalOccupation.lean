import Transition.EmpiricalPortLimit

namespace Transition.Empirical
open P8Hardcore Finset Filter
open scoped Topology
noncomputable section
open Classical

def rootOccupied {d r : ℕ} (a : PortPattern d r) : ℝ :=
  if a.2.2 (rootWord d r) then 1 else 0

theorem empirical_mean_rootOccupied {n d : ℕ} (G : Graph n)
    (ports : Fin n → Fin d → Fin n) (X : State G) (r : ℕ) :
    mean (empiricalPattern G ports X r) rootOccupied = (X.val.card:ℝ)/n := by
  rw [empiricalPattern_mean]
  simp only [rootOccupied,portPattern,rootWord_endpoint,decide_eq_true_eq,← sum_filter]
  rw [filter_univ_mem,sum_const,nsmul_eq_mul,mul_one]

theorem empirical_occupation_limit {n : ℕ → ℕ} {d r : ℕ}
    (G : ∀ i, Graph (n i)) (ports : ∀ i, Fin (n i) → Fin d → Fin (n i))
    (X : ∀ i, State (G i)) {q : PortPattern d r → ℝ}
    (hq : Tendsto (fun i => empiricalPattern (G i) (ports i) (X i) r) atTop (𝓝 q)) :
    Tendsto (fun i => (d:ℝ) * ((X i).val.card/(n i:ℝ))) atTop (𝓝 (d*mean q rootOccupied) ) := by
  have hc : Continuous (fun p : PortPattern d r → ℝ => mean p rootOccupied) := by
    unfold mean
    fun_prop
  have h := (hc.continuousAt.tendsto.comp hq).const_mul (d:ℝ)
  simpa only [Function.comp_def,empirical_mean_rootOccupied] using h

theorem mass_of_upper_violation {S : Type*} [Fintype S] {μ v : S → ℝ}
    (hμ : IsProbability μ) {D a : ℝ} (ha : 0 ≤ a) (hv : ∀ x, v x ≤ D) :
    mean μ v - a ≤ D*mean μ (fun x => if a < v x then 1 else 0) := by
  have hx (x : S) : v x ≤ a + D*(if a < v x then 1 else 0) := by
    by_cases h : a < v x
    · rw [if_pos h,mul_one]
      linarith only [ha,hv x]
    · simpa [h] using le_of_not_gt h
  have h := sum_le_sum (s := univ) fun x _ => mul_le_mul_of_nonneg_left (hx x) (hμ.1 x)
  simp only [mul_add,sum_add_distrib,← sum_mul,mul_left_comm (μ _) D,← mul_sum,hμ.2,one_mul] at h
  exact sub_le_iff_le_add.mpr (by simpa only [mean, add_comm a] using h)

theorem mass_of_lower_violation {S : Type*} [Fintype S] {μ v : S → ℝ}
    (hμ : IsProbability μ) {D a : ℝ} (ha : a ≤ D) (hv : ∀ x, 0 ≤ v x) :
    a - mean μ v ≤ D*mean μ (fun x => if v x < a then 1 else 0) := by
  have hx (x : S) : a ≤ v x + D*(if v x < a then 1 else 0) := by
    by_cases h : v x < a
    · rw [if_pos h,mul_one]
      linarith only [ha,hv x]
    · simpa [h] using le_of_not_gt h
  have h := sum_le_sum (s := univ) fun x _ => mul_le_mul_of_nonneg_left (hx x) (hμ.1 x)
  simp only [mul_add,sum_add_distrib,← sum_mul,mul_left_comm (μ _) D,← mul_sum,hμ.2,one_mul] at h
  apply sub_le_iff_le_add.mpr
  unfold mean
  linarith only [h]

end
end Transition.Empirical

#print axioms Transition.Empirical.empirical_occupation_limit
#print axioms Transition.Empirical.mass_of_upper_violation
#print axioms Transition.Empirical.mass_of_lower_violation
