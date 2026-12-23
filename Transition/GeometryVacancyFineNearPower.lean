import Transition.GeometryVacancyFineNear
namespace Transition.Field.Fine.Refined
noncomputable section
open Real P8Hardcore Finset Classical Filter Vacancy
variable {n d : ℕ} {G : Graph n} {S T : Finset (Fin n)}
variable {l s θ : ℝ} {p : Fin n → ℝ} {H : Finset (Fin n)}
variable {a b t u v D : ℝ}

namespace Degree
variable (q : Degree d)
include q

theorem absorb {j : ℕ} (hj : j ≤ 22) (ha : a ≤ 1000000000)
    (h : 0.0001 ≤ t-u) :
    a*L d^j*power d (-t) ≤ power d (-u) := by
  have h₁ := (mul_le_mul_of_nonneg_right ha (pow_nonneg (zero_le_one.trans q.hl) j)).trans (q.grow hj h)
  refine (mul_le_mul_of_nonneg_right h₁ (rpow_nonneg q.hp.le _)).trans_eq ?_
  unfold power
  rw [← rpow_add q.hp]
  congr 1
  ring

theorem decay {j : ℕ} (hj : j ≤ 22) (ht : 0.0001 ≤ t) :
    L d^j*power d (-t) ≤ 0.000000001 := by
  have h := q.absorb hj (le_refl 1000000000) (show 0.0001 ≤ t-0 by linarith)
  rw [show power d (-0) = 1 by simp [power]] at h
  linarith only [h]

theorem pay (ht : 0.0001 ≤ t) : power d (-t) ≤ 0.000000001 := by
  simpa only [pow_zero,one_mul] using q.decay (by decide : 0 ≤ 22) ht

theorem mono (ht : u ≤ t) : power d (-t) ≤ power d (-u) :=
  rpow_le_rpow_of_exponent_le q.one (neg_le_neg ht)

theorem prod (a b : ℝ) : power d a*power d b = power d (a+b) :=
  (rpow_add q.hp _ _).symm

theorem split (a b : ℝ) (he : a+b = t) : power d (-t) = power d (-a)*power d (-b) := by
  rw [q.prod,← neg_add,he]

end Degree
end
end Transition.Field.Fine.Refined
#print axioms Transition.Field.Fine.Refined.Degree.decay
