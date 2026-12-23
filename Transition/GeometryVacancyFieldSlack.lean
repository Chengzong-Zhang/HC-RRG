import Transition.GeometryVacancyFieldExterior
import Transition.GeometryLargeProfile

namespace Transition.Field
noncomputable section
open P8Hardcore Real Finset Classical Filter Vacancy
variable {κ β C : ℝ}

theorem exponents (hC : 1 ≤ C) :
    0 < jointSmall C/10000 ∧ jointSmall C/10000 ≤ 0.001 ∧
    0 < jointKappa C ∧ jointKappa C ≤ jointSmall C/10000/100 := by
  have hp : 0 < C+1 := by linarith
  have h : 0 < jointSmall C := by unfold jointSmall; positivity
  have h₁ : jointSmall C ≤ 0.000001 := (div_le_iff₀ hp).mpr (by linarith)
  have he : jointKappa C = (jointSmall C)^2/10000 := rfl
  rw [he]
  refine ⟨by positivity,by linarith,by positivity,?_⟩
  linarith only [mul_le_mul_of_nonneg_left h₁ h.le,h]

theorem exterior_slack (hk : 0 < κ) (hk' : κ ≤ β/100) :
    ∀ᶠ d in atTop, 1.05*power d (-β/5) ≤ 0.01 ∧
    power d (-κ/3)+3*L d*power d (-β/5) ≤ power d (-2*(κ/10)) ∧
    2.1*power d (-β/6)+power d (-β)*L d^2+1.05*power d (-β/5) ≤ power d (-2*(κ/10)) := by
  filter_upwards [large_degree,slack (by positivity : 0 < κ/10)] with d hd hh
  have h₀ : (1:ℝ) ≤ d := by exact_mod_cast hd.1
  have hp : 0 < (d:ℝ) := by linarith
  have hL : 1 ≤ L d := by linarith [hd.2]
  have h₁ : power d (-β/5) ≤ power d (-κ/3) :=
    rpow_le_rpow_of_exponent_le h₀ (by linarith)
  have h₂ : power d (-β/6) ≤ power d (-κ/3) :=
    rpow_le_rpow_of_exponent_le h₀ (by linarith)
  have h₃ : power d (-β) ≤ power d (-κ/3) :=
    rpow_le_rpow_of_exponent_le h₀ (by linarith)
  have h₄ : 0 ≤ power d (-κ/3) := rpow_nonneg hp.le _
  have h₅ : power d (-2*(κ/10)) ≤ 1 :=
    rpow_le_one_of_one_le_of_nonpos h₀ (by linarith)
  have hh' : power d (κ/10)*power d (-κ/3) ≤ power d (-2*(κ/10)) := by
    unfold power
    rw [← rpow_add hp]
    exact rpow_le_rpow_of_exponent_le h₀ (by linarith)
  have hb := (mul_le_mul_of_nonneg_right hh.le h₄).trans hh'
  have hw := mul_le_mul_of_nonneg_right (show 1 ≤ L d^2 from one_le_pow₀ hL) h₄
  have hx := mul_le_mul_of_nonneg_right (show L d ≤ L d^2 by nlinarith) h₄
  refine ⟨?_,?_,?_⟩
  · linarith only [hb,hw,h₅,h₁,h₄]
  · linarith only [hb,hw,hx,h₄,mul_le_mul_of_nonneg_left h₁ (by linarith : 0 ≤ L d)]
  · linarith only [hb,hw,h₄,h₁,h₂,mul_le_mul_of_nonneg_right h₃ (sq_nonneg (L d))]

theorem large_exterior {d : ℕ} {s b B M : ℝ} (r : Ready d β) (hs : Scale d s)
    (h₀ : 1.05*power d (-β/5) ≤ 0.01)
    (h₁ : power d (-κ/3)+3*L d*power d (-β/5) ≤ power d (-2*(κ/10)))
    (h₂ : 2.1*power d (-β/6)+power d (-β)*L d^2+1.05*power d (-β/5) ≤ power d (-2*(κ/10)))
    (hb : exp b ≤ 1.05) (hb' : 0.48 ≤ h b)
    (hB : (1+β/5)*L d ≤ B) (hB' : B ≤ h b*s+power d (-κ/3))
    (hM : 0 ≤ M) (hM' : M ≤ 2.1*power d (-β/6)+power d (-β)*L d^2) :
    ∃ x ∈ Set.Ioc (0:ℝ) 0.15, -0.1 ≤ b-x ∧
      slope d s x b ≤ power d (-2*(κ/10)) ∧
      |(B+M)-(L d+b-log x)| ≤ power d (-2*(κ/10)) := by
  obtain ⟨x,hx,_⟩ := exterior_exists r.hd b B
  have hx' := exterior_small r hx hb hB
  have hx₀ := hx'.trans h₀
  obtain ⟨h₃,h₄⟩ := exterior_profile (M:=M) r.hd hx hs.1.le
    (by rw [mul_comm]; exact hB' : B ≤ s*h b+power d (-κ/3))
  obtain ⟨_,hu,_⟩ := scale_sandwich r.hd r.logbig hs
  refine ⟨x,⟨hx.1,by linarith⟩,by linarith [logistic_lower_activity hb'],?_,?_⟩
  · have hp : 0 ≤ power d (-β/5) := rpow_nonneg (Nat.cast_nonneg d) _
    linarith only [h₃,h₁,mul_le_mul_of_nonneg_left hx' hs.1.le,
      mul_le_mul_of_nonneg_right hu hp,mul_nonneg (by linarith [r.hL] : 0 ≤ L d) hp]
  · rw [abs_of_nonneg hM] at h₄
    linarith only [h₄,h₂,hM',hx']

end
end Transition.Field
#print axioms Transition.Field.exterior_slack
#print axioms Transition.Field.large_exterior
