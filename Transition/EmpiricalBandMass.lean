import Transition.EmpiricalOccupation

namespace Transition.Empirical
open Classical Finset P8Hardcore
noncomputable section

theorem mass_outside_band {Ω : Type} [Fintype Ω] {μ f : Ω → ℝ}
    (hμ : IsProbability μ) {D a b ε : ℝ} (hD : 0 < D)
    (hε : 0 < ε) (ha : a ≤ D) (hb : 0 ≤ b) (hf : ∀ x, 0 ≤ f x ∧ f x ≤ D)
    (hfail : ¬(a-ε < mean μ f ∧ mean μ f < b+ε)) :
    ε/(2*D) ≤ mean μ (fun x => if f x ≤ a-ε/2 ∨ b+ε/2 ≤ f x then 1 else 0) := by
  rcases not_and_or.mp hfail with hlo|hhi
  · have he := mass_of_lower_violation hμ (show a-ε/2 ≤ D by linarith) (fun x => (hf x).1)
    have hm : mean μ (fun x => if f x < a-ε/2 then 1 else 0) ≤
        mean μ (fun x => if f x ≤ a-ε/2 ∨ b+ε/2 ≤ f x then 1 else 0) := by
      unfold mean
      apply sum_le_sum
      intro x _
      apply mul_le_mul_of_nonneg_left _ (hμ.1 x)
      by_cases hx : f x < a-ε/2
      · simp [hx,hx.le]
      · simp [hx]; split <;> norm_num
    apply (div_le_iff₀ (by positivity : 0 < 2*D)).mpr
    have hh := mul_le_mul_of_nonneg_left hm hD.le
    linarith only [le_of_not_gt hlo,he,hh]
  · have he := mass_of_upper_violation hμ (show 0 ≤ b+ε/2 by linarith) (fun x => (hf x).2)
    have hm : mean μ (fun x => if b+ε/2 < f x then 1 else 0) ≤
        mean μ (fun x => if f x ≤ a-ε/2 ∨ b+ε/2 ≤ f x then 1 else 0) := by
      unfold mean
      apply sum_le_sum
      intro x _
      apply mul_le_mul_of_nonneg_left _ (hμ.1 x)
      by_cases hx : b+ε/2 < f x
      · simp [hx,hx.le]
      · simp [hx]; split <;> norm_num
    apply (div_le_iff₀ (by positivity : 0 < 2*D)).mpr
    have hh := mul_le_mul_of_nonneg_left hm hD.le
    linarith only [le_of_not_gt hhi,he,hh]

end
end Transition.Empirical

#print axioms Transition.Empirical.mass_outside_band
