import Transition.GeometryVacancyTests
import Transition.GeometryVacancyLow
namespace Transition.Vacancy
noncomputable section
open P8Hardcore Real Finset Classical Filter
variable {n d : ℕ} {G : Graph n} {H Y : Finset (Fin n)} {w : Fin n → ℝ} {β : ℝ}

theorem hit_small (r : Ready d β) (hs : y d β ≤ 0.01) (hn : 1 ≤ y d β^2*N n d)
    (hH : H.card < n) (hY : Y.card = ⌊y d β*N n d⌋₊) (hy : Y ⊆ H)
    (hw : ∀ i, 0 ≤ w i ∧ w i ≤ 0.514)
    (hout : ∀ i ∈ Y, 0.9*d ≤ (d:ℝ)-degreeInto G H i)
    (hv : 0 ≤ slotHits G d H Y w) {q : ℝ} (hq : 0 < q) (hq' : q ≤ 1)
    (hv' : slotHits G d H Y w ≤ q) :
    0.40*y d β*q^d ≤ hitMean d q (slotHits G d H Y w) := by
  have hy' : 0 < y d β := rpow_pos_of_pos r.hp _
  obtain ⟨h₀,h₁⟩ := wmean_range Y hw
  have hh := hit_weight r hn hH hY hy hw (by norm_num) hout hv
  have hz : 0 ≤ y d β-y d β^2 := by nlinarith
  have ha : 0.42*y d β ≤ d*slotHits G d H Y w := by
    linarith only [hh,mul_le_mul_of_nonneg_left h₀ hz,mul_le_mul_of_nonneg_left hs hy'.le,hy']
  refine le_trans ?_ (hit_lower hq hq' hv hv' (by positivity) ha)
  exact mul_le_mul_of_nonneg_right (by nlinarith) (pow_nonneg hq.le _)

theorem low_gap (r : Ready d β) {B : ℝ} (hB : B ≤ 0.986*L d) :
    power d (-0.988) ≤ 0.1*y d β*exp (-B) := by
  have h₁ : power d (-0.988) * power d β ≤ y d β*exp (-B) := by
    unfold y power
    rw [← rpow_add r.hp,rpow_def_of_pos r.hp,rpow_def_of_pos r.hp,← exp_add,exp_le_exp]
    unfold L at hB
    linarith only [hB,mul_le_mul_of_nonneg_right r.small
      (log_nonneg r.one),log_nonneg r.one]
  have h₂ : 10 ≤ power d β := by linarith only [r.margin,(one_le_pow₀ r.hL : 1 ≤ L d^2)]
  have h₃ : 0 ≤ power d (-0.988) := rpow_nonneg (Nat.cast_nonneg d) _
  linarith only [h₁,mul_le_mul_of_nonneg_left h₂ h₃]

theorem low_total (r : Ready d β) (hy : y d β ≤ 0.01)
    (hn : 0 < n) (hG : ∀ i, (G.neighborSet i).ncard = d) (he : allEvents d β n G)
    (hs : (H.card:ℝ) ≤ cap d β*n)
    (hw : ∀ i, 0 ≤ w i ∧ w i ≤ 0.514) (hsw : ∀ i ∉ H, w i = 0)
    (hB : mass d w ≤ 0.986*L d) :
    0.1*exp (-mass d w) ≤ (1-slotMass G d H w)^d ∧
    |total G H (rounded d ∘ w) 1-((n-H.card:ℕ):ℝ)*(1-slotMass G d H w)^d| ≤
      ((n-H.card:ℕ):ℝ)*((1-slotMass G d H w)^d/10) := by
  obtain ⟨hH,hH'⟩ := size_small r r.pos.le le_rfl hn hs
  have hx := (slot_ranges r.hd hG hH hH' ∅ hw).1
  have hl := slot_lower r r.pos.le le_rfl hn hs hw hsw (by linarith [r.hL]) hx
  have h₁ := (mul_le_mul_of_nonneg_right (by linarith [r.negligible] : 0.1 ≤ 1-2*tiny d β)
    (exp_nonneg _)).trans hl
  refine ⟨h₁,relative_total r hG he hs hw hsw ((low_gap r hB).trans ?_)⟩
  exact (mul_le_mul_of_nonneg_right (by linarith : 0.1*y d β ≤ 0.1) (exp_nonneg _)).trans h₁

end
end Transition.Vacancy
#print axioms Transition.Vacancy.low_total
