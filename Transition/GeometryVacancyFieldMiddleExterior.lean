import Transition.GeometryVacancyFieldMiddleSlack
namespace Transition.Field
noncomputable section
open Real P8Hardcore Finset Classical Filter Vacancy
variable {C l β : ℝ} {n d : ℕ} {G : Graph n} {H : Finset (Fin n)} {p : Fin n → ℝ}

variable {κ : ℝ}

theorem middle_exterior {s b x B m : ℝ} (r : Ready d β) (hs : Scale d s)
    (h₀ : power d (-β/5)+√(y d β) ≤ 0.01)
    (h₁ : power d (-κ/3)+2*y d β+3*L d*(power d (-β/5)+√(y d β)) ≤ power d (-2*(κ/10)))
    (h₂ : power d (-β/5) ≤ power d (-2*(κ/10)))
    (hl : exp b ≤ 1.05) (hb : 0.48 ≤ h (b-max 0 (m-√(y d β))))
    (hB : B ≤ h (b-max 0 (m-√(y d β)))*s+power d (-κ/3)+2*y d β)
    (hx : exterior d b B x) (hm : |m-x| ≤ power d (-β/5)) :
    x ∈ Set.Ioc (0:ℝ) 0.15 ∧ -0.1 ≤ b-x ∧
      slope d s x b ≤ power d (-2*(κ/10)) ∧
      |(B+m)-(L d+b-log x)| ≤ power d (-2*(κ/10)) := by
  have hδ : 0 ≤ power d (-β/5)+√(y d β) :=
    add_nonneg (rpow_nonneg r.hp.le _) (sqrt_nonneg _)
  have h₃ : b-max 0 (m-√(y d β))-(b-x) ≤ power d (-β/5)+√(y d β) := by
    linarith only [(abs_le.mp hm).1,le_max_right (0:ℝ) (m-√(y d β))]
  have h₄ : -0.1 ≤ b-x := by linarith only [logistic_lower_activity hb,h₀,h₃]
  obtain ⟨_,hu,_⟩ := scale_sandwich r.hd r.logbig hs
  have he := exterior_log r.hd hx
  refine ⟨⟨hx.1,by linarith only [h₄,add_one_le_exp b,hl]⟩,h₄,?_,?_⟩
  · unfold slope
    linarith only [he,hB,h₁,mul_le_mul_of_nonneg_left (logistic_shift hδ h₃) hs.1.le,
      mul_le_mul_of_nonneg_right hu hδ,mul_nonneg (by linarith [r.hL] : 0 ≤ L d) hδ]
  · rw [← he,add_sub_add_left_eq_sub]
    exact hm.trans h₂

end
end Transition.Field
#print axioms Transition.Field.middle_exterior
