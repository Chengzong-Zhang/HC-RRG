import Transition.GeometryVacancyFieldPenalty

namespace Transition.Field
noncomputable section
open P8Hardcore Real Finset Classical Filter Vacancy
variable {n d : ℕ} {G : Graph n} {H : Finset (Fin n)} {p : Fin n → ℝ} {β l : ℝ}

theorem tiny_product (r : Ready d β) : tiny d β*L d ≤ 1 := by
  have ht := r.ht
  have hl := r.hL
  have hd := r.hp
  have he : tiny d β^2 * power d β = 1 := by
    unfold tiny power
    rw [sq,← rpow_add hd,← rpow_add hd,show (-β/2+-β/2+β) = 0 by ring,rpow_zero]
  have h := mul_le_mul_of_nonneg_left r.margin.le (sq_nonneg (tiny d β))
  have hs : (tiny d β*L d)^2 ≤ 1 := by
    rw [mul_pow]
    linarith only [h,he,mul_nonneg (sq_nonneg (tiny d β)) (sq_nonneg (L d))]
  nlinarith

theorem clipped_scale (r : Ready d β) (hn : 0 < n) (e : Equations G l p)
    (hc : CriticalCut 1000 (tiny d β) d G)
    (ha : ∀ i ∉ H, p i ≤ power d (-β)) (hM : M d H p ≤ 2*L d)
    {t : ℝ} (ht : trunc d β ≤ t)
    (hexc : (graphExcess G H (high (· ∈ H) p) t:ℝ) ≤ L d^2*N n d)
    (x : Fin n → ℝ) (hx : ∀ i, 0 ≤ x i ∧ x i ≤ power d (-β)) (hz : ∀ i ∈ H, x i = 0)
    (hx' : Vacancy.mass d x ≤ 2*L d) :
    let A := row G (low (· ∈ H) p)
    Vacancy.mass d (fun i => x i*|clippedLog G H l p t i-A i|) ≤
      100*tiny d β*L d^2 := by
  intro A
  have hd := r.hp
  have hn' : 0 < (n:ℝ) := by positivity
  have hp : 0 ≤ (d:ℝ)/n := by positivity
  have hl : 0 < L d := by linarith [r.hL]
  have hb := r.pos
  have hD : 0 ≤ power d (-β) := rpow_nonneg hd.le _
  have htt := r.ht
  have h₁ := weighted_error r hn hc x _ hx
    (low_range e.range (A:=(· ∈ H)) ha hD) hx' hM
  have hm : 0 ≤ M d H p := mul_nonneg hp (sum_nonneg (fun i _ =>
    (low_range e.range (A:=(· ∈ H)) ha hD i).1))
  have h₂ : Vacancy.mass d (fun i => x i*A i) ≤ 5*L d^2 := by
    have hh := (abs_le.mp h₁).2
    change Vacancy.mass d (fun i => x i*A i)-Vacancy.mass d x*M d H p ≤ _ at hh
    linarith only [hh,mul_le_mul hx' hM hm (by positivity),
      mul_le_mul_of_nonneg_right r.negligible (sq_nonneg (L d)),sq_nonneg (L d)]
  have h₃ : L d*Vacancy.mass d x + Vacancy.mass d (fun i => x i*A i) ≤ 7*L d^2 := by
    linarith only [h₂,mul_le_mul_of_nonneg_left hx' hl.le]
  have h₄ := clipped_weighted r e ha ht x hx hz
  try dsimp only at h₄
  rw [raw_excess G H _ ((rpow_nonneg hd.le _ : 0 ≤ trunc d β).trans ht)] at h₄
  have h₅ := mul_le_mul_of_nonneg_left hexc (by positivity : 0 ≤ 2*β*L d*power d (-β))
  have h₆ := mul_le_mul_of_nonneg_left h₃
    (by positivity : 0 ≤ 8*power d (-β))
  have h₇ : (d:ℝ)/n*(L d^2*N n d) = L d^2 := by
    unfold N
    field_simp
    <;> ring
  have h₈ := mul_le_mul_of_nonneg_left h₄ hp
  have he : power d (-β) = tiny d β*tiny d β := by
    unfold tiny power
    rw [← rpow_add hd]
    congr 1
    ring
  have h₉ : power d (-β) ≤ tiny d β := by
    rw [he]
    exact mul_le_of_le_one_left htt.le (by linarith [r.negligible])
  have h₁₀ : β*L d*power d (-β) ≤ tiny d β := by
    rw [he]
    have h := mul_le_mul_of_nonneg_right (tiny_product r) htt.le
    linarith only [h,mul_le_mul_of_nonneg_right r.small
      (mul_nonneg hl.le (mul_nonneg htt.le htt.le)),htt]
  refine h₈.trans ?_
  unfold Vacancy.mass at h₆
  unfold A at h₆
  linarith only [h₆,mul_le_mul_of_nonneg_left h₅ hp,congrArg
    ((2*β*L d*power d (-β))*·) h₇,mul_le_mul_of_nonneg_right h₉ (sq_nonneg (L d)),
    mul_le_mul_of_nonneg_right h₁₀ (sq_nonneg (L d)),mul_pos htt (sq_pos_of_pos hl)]

end
end Transition.Field
#print axioms Transition.Field.clipped_scale

