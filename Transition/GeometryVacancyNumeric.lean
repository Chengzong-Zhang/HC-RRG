import Transition.GeometryVacancyTiny

namespace Transition.Vacancy
noncomputable section
open Real
variable {m t q z u w k g : ℝ}

theorem total_arithmetic (hm : 0 < m) (ht : 0 ≤ t) (ht' : t ≤ 0.0001)
    (hq : (1-3*t)*m ≤ q) (hq' : q ≤ (1+2*t)*m)
    (h₁ : |z-q| ≤ 2*t*m) (h₂ : u ≤ z) (h₃ : z ≤ (1+2*t)*u) :
    (1-7*t)*m ≤ u ∧ u ≤ (1+4*t)*m := by
  obtain ⟨ha,hb⟩ := abs_le.mp h₁
  refine ⟨?_,by linarith only [hq',hb,h₂]⟩
  apply le_of_mul_le_mul_left _ (by positivity : 0 < 1+2*t)
  linarith only [h₃,ha,hq,mul_nonneg (sq_nonneg t) hm.le]

theorem test_arithmetic (hm : 0 < m) (ht : 0 ≤ t) (ht' : t ≤ 0.0001)
    (hg : 0 ≤ g) (hg' : g ≤ 1)
    (hu : (1-7*t)*m ≤ u) (hu' : u ≤ (1+4*t)*m)
    (hq : (1-3*t)*m ≤ q)
    (h₁ : g*q-2*t*m ≤ k) (h₂ : k ≤ (1+2*t)*w) (hw : 0 ≤ w) :
    (g-20*t)*u ≤ w := by
  have h₃ : (g-7*t)*m ≤ w := by
    apply le_of_mul_le_mul_left _ (by positivity : 0 < 1+2*t)
    linarith only [h₁,h₂,mul_le_mul_of_nonneg_left hq hg,
      mul_le_mul_of_nonneg_right hg' (mul_nonneg ht hm.le),mul_nonneg (sq_nonneg t) hm.le]
  linarith only [h₃,mul_le_mul_of_nonneg_left hu' hg,
    mul_le_mul_of_nonneg_left hu ht,mul_le_mul_of_nonneg_right hg' (mul_nonneg ht hm.le),
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ht' ht) hm.le,mul_nonneg ht hm.le]

theorem relative_arithmetic {v y : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 0.0001)
    (hq : 0 ≤ q) (hy : 0 ≤ y) (hz : |z-q| ≤ q/10) (hu : u ≤ z)
    (hk : |k-v| ≤ v/10) (hv : 0.40*y*q ≤ v) (hw : k ≤ (1+2*t)*w) :
    0.25*y*u ≤ w := by
  have hu' : u ≤ 1.1*q := by linarith only [(abs_le.mp hz).2,hu]
  apply le_of_mul_le_mul_left _ (by positivity : 0 < 1+2*t)
  linarith only [hw,(abs_le.mp hk).1,hv,mul_le_mul_of_nonneg_left hu' hy,
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hu' hy) ht,
    mul_le_mul_of_nonneg_right ht' (mul_nonneg hy hq),mul_nonneg hy hq]

end
end Transition.Vacancy
#print axioms Transition.Vacancy.test_arithmetic
