import Transition.EscapeRow
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Integral.Bochner.Basic

namespace Transition.EscapeMarks
open Classical Filter MeasureTheory
noncomputable section
variable {d : ℕ}
set_option maxHeartbeats 1200000

/-- Testing by the positive part converts the integral inequality to a
pointwise inequality. Compact support suffices even for unbounded tests. -/
theorem tested_nonpositive {Ω : Type} [TopologicalSpace Ω] [T2Space Ω]
    [MeasurableSpace Ω] [OpensMeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {K : Set Ω} (hc : IsCompact K) (hs : ∀ᵐ x ∂μ, x ∈ K)
    {g : Ω → ℝ} (hg : Continuous g)
    (ht : ∀ f : Ω → ℝ, Continuous f → (∀ x, 0 ≤ f x) → (∫ x, f x * g x ∂μ) ≤ 0) :
    ∀ᵐ x ∂μ, g x ≤ 0 := by
  let f (x : Ω) := max (g x) 0
  have hf : Continuous f := hg.max continuous_const
  have hi := (hf.mul hg).continuousOn.integrableOn_compact (μ := μ) hc
  rw [IntegrableOn,Measure.restrict_eq_self_of_ae_mem hs] at hi
  have hn (x : Ω) : 0 ≤ f x * g x := by
    rcases le_total 0 (g x) with h|h
    · exact mul_nonneg (le_max_right _ _) h
    simp [f,max_eq_right h]
  have hz := (integral_eq_zero_iff_of_nonneg hn hi).mp
    (le_antisymm (ht f hf (fun _ => le_max_right _ _)) (integral_nonneg hn))
  filter_upwards [hz] with x hx
  by_contra! hp
  exact (mul_pos (hp.trans_le (le_max_left _ _)) hp).ne' hx

theorem gap_continuous (j : Probe d) : Continuous (gapTest j) := by
  change Continuous (fun x => gapTest j x)
  have he (x : Row d) (i : ℕ) :
      (if i=0 then 1-x.2.1 else 1) = 1-(if i=0 then 1 else 0)*x.2.1 := by
    split <;> ring
  rcases j with _ | (_ | i) <;>
    simp only [gapTest,activity,column,covered,payoff,tiltedColumn,outflow,
      weightedExcess,he] <;> fun_prop

/-- The coordinates are λ, θ, |S|/N, a and x₀ through x_K.
Here r = x₀, ρ = 1-θ, F = dλ exp(-a-θr). -/
def Balance (x : Row d) : Prop :=
  activity x * (1-eps d) ≤ x.2.2.2.1 ∧
  activity x * ((1-x.2.1)*column x 0 - eps d) ≤ column x 1 ∧
  ∀ i : ℕ, 1 ≤ i → i < K d →
    activity x * (column x i - eps d) ≤ ((i:ℝ)+1) * column x (i+1)

theorem balance_of_gap (hk : 1 ≤ K d) (x : Row d)
    (h : ∀ j : Probe d, j ≠ some none → gapTest j x ≤ 0) : Balance x := by
  refine ⟨sub_nonpos.mp (h none (by simp)),?_,?_⟩
  · simpa [payoff,tiltedColumn,outflow] using
      sub_nonpos.mp (h (some (some ⟨0,hk⟩)) (by simp))
  intro i hi hik
  simpa [payoff,tiltedColumn,outflow,show i ≠ 0 by omega] using
    sub_nonpos.mp (h (some (some ⟨i,hik⟩)) (by simp))

theorem balance_of_tests {μ : Measure (Row d)} [IsProbabilityMeasure μ]
    (hk : 1 ≤ K d) (hs : ∀ᵐ x ∂μ, x ∈ rows d)
    (ht : ∀ j : Probe d, j ≠ some none → ∀ m : Row d → ℝ, Continuous m →
      (∀ x, 0 ≤ m x) → (∫ x, m x * gapTest j x ∂μ) ≤ 0) :
    ∀ᵐ x ∂μ, Balance x := by
  have hh (j : Probe d) : ∀ᵐ x ∂μ, j ≠ some none → gapTest j x ≤ 0 := by
    by_cases hj : j = some none
    · exact Eventually.of_forall fun _ h => (h hj).elim
    exact (tested_nonpositive isCompact_Icc hs (gap_continuous j) (ht j hj)).mono fun _ h _ => h
  filter_upwards [ae_all_iff.mpr hh] with x hx
  exact balance_of_gap hk x hx

end
end Transition.EscapeMarks
#print axioms Transition.EscapeMarks.tested_nonpositive
#print axioms Transition.EscapeMarks.balance_of_tests
