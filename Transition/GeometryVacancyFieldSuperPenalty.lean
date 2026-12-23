import Transition.GeometryVacancyFieldSuperLocal
namespace Transition.Field
noncomputable section
open Real P8Hardcore Finset Classical Filter Vacancy
variable {C l β : ℝ} {n d : ℕ} {G : Graph n} {H : Finset (Fin n)} {p : Fin n → ℝ}

namespace Supersolution
variable {t : ℝ}

theorem clipped_error (r : Ready d β) (e : Supersolution G l p)
    (ha : ∀ i ∉ H, p i ≤ power d (-β)) {t : ℝ} (ht : trunc d β ≤ t)
    (i : Fin n) (hi : i ∉ H) :
    let A := row G (low (· ∈ H) p) i
    let R := raw G H (high (· ∈ H) p) i
    |clippedLog G H l p t i - A| ≤
      8*power d (-β)*(L d + A) + (if t < R then 2*β*L d else 0)+2*mismatch G l p i := by
  intro A R
  obtain ⟨hR,h₁,h₂⟩ := e.low_equation r ha i hi
  have hR' : R ≤ 1 := by
    unfold R raw
    rw [if_pos hi]
    apply prod_le_one
    · exact fun j _ => sub_nonneg.mpr ((high_range _ e.range j).2.trans (by norm_num))
    · exact fun j _ => sub_le_self _ (high_range _ e.range j).1
  obtain ⟨h₃,h₄⟩ := cap_penalty r hR hR' ht
  have hp := (e.sites i).1
  have hl := e.activity
  have ht' : 0 < t := lt_of_lt_of_le (rpow_pos_of_pos r.hp _) ht
  have hh := lt_min hR ht'
  have he : clippedLog G H l p t i = log (l*R/p i) - (log R-log (min R t)) := by
    change log (l*min R t/p i) = _
    rw [log_div (mul_pos hl hh).ne' hp.ne',log_mul hl.ne' hh.ne',
      log_div (mul_pos hl hR).ne' hp.ne',log_mul hl.ne' hR.ne']
    ring
  change 0 ≤ log (l*R/p i)-A at h₁
  change log (l*R/p i)-A ≤ 8*power d (-β)*(L d+A)+2*mismatch G l p i at h₂
  change 0 ≤ log R-log (min R t) at h₃
  change log R-log (min R t) ≤ if t < R then 2*β*L d else 0 at h₄
  rw [he,abs_le]
  constructor <;> linarith only [h₁,h₂,h₃,h₄,show 0 ≤ mismatch G l p i from abs_nonneg _]

theorem clipped_weighted (r : Ready d β) (e : Supersolution G l p)
    (ha : ∀ i ∉ H, p i ≤ power d (-β)) {t : ℝ} (ht : trunc d β ≤ t)
    (x : Fin n → ℝ) (hx : ∀ i, 0 ≤ x i ∧ x i ≤ power d (-β)) (hz : ∀ i ∈ H, x i = 0) :
    let A := row G (low (· ∈ H) p)
    let Z := univ.filter fun i => t < raw G H (high (· ∈ H) p) i
    (∑ i, x i*|clippedLog G H l p t i - A i|) ≤
      8*power d (-β)*(L d*(∑ i, x i)+(∑ i, x i*A i)) +
      2*β*L d*power d (-β)*Z.card+2*power d (-β)*totalMismatch G l p := by
  intro A Z
  have hL : 0 < L d := by linarith [r.hL]
  have hb := r.pos
  have hd : 0 ≤ power d (-β) := rpow_nonneg r.hp.le _
  have he : (Z.card:ℝ) = ∑ i, if t < raw G H (high (· ∈ H) p) i then (1:ℝ) else 0 := by
    rw [sum_boole]
  unfold totalMismatch
  rw [he,mul_sum,← sum_add_distrib,mul_sum,mul_sum,← sum_add_distrib,mul_sum,← sum_add_distrib]
  apply sum_le_sum
  intro i _
  have hmi : 0 ≤ mismatch G l p i := abs_nonneg _
  by_cases hi : i ∈ H
  · rw [hz i hi]
    simp only [zero_mul,mul_zero,add_zero,zero_add]
    split <;> positivity
  have hh := mul_le_mul_of_nonneg_left (clipped_error r e ha ht i hi) (hx i).1

  unfold A
  split_ifs at hh ⊢ <;> linarith only [hh,mul_le_mul_of_nonneg_right (hx i).2 hmi,
    mul_le_mul_of_nonneg_right (hx i).2 (by positivity : 0 ≤ 2*β*L d)]

end Supersolution
end
end Transition.Field
#print axioms Transition.Field.Supersolution.clipped_weighted

