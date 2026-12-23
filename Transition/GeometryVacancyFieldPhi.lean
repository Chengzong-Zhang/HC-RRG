import Transition.GeometryVacancyLemma
import Transition.InsertionMoments
import Transition.GeometryLargeProfile

namespace Transition.Field
noncomputable section
open P8Hardcore Real Finset Classical Filter
variable {s t D l : ℝ}

def phi (s t : ℝ) := -Real.log (1-t/(1-s))
def z (l s : ℝ) := Real.log (l*(1-s)/s)

theorem phi_lower (hs : 0 ≤ s) (ht : 0 ≤ t) (hst : s+t < 1) :
    t ≤ phi s t := by
  have h : 0 < 1-s := by linarith
  have hh : 0 < 1-t/(1-s) := sub_pos.mpr ((div_lt_one h).mpr (by linarith))
  have hv := log_le_sub_one_of_pos hh
  unfold phi
  linarith only [hv,le_div_self ht h (by linarith : 1-s ≤ 1)]

theorem phi_cost (hs : 0 ≤ s) (hs' : s ≤ 0.01) (ht : 0 ≤ t) (ht' : t ≤ 0.514) :
    0 ≤ phi s t-phi 0 t ∧ phi s t-phi 0 t ≤ 3*s*t := by
  have h : 0 < 1-s := by linarith
  have hh : 0 < 1-t/(1-s) := sub_pos.mpr ((div_lt_one h).mpr (by linarith))
  have h₁ : 0 < 1-t := by linarith
  have h₂ : 0 < 1-s-t := by linarith
  have he : phi s t-phi 0 t = log (1+s*t/(1-s-t)) := by
    unfold phi
    rw [sub_zero,div_one,neg_sub_neg,← log_div h₁.ne' hh.ne']
    congr 1
    rw [show 1-t/(1-s)=(1-s-t)/(1-s) by field_simp]
    field_simp
    ring
  rw [he]
  have hv : s*t/(1-s-t) ≤ 3*s*t := by
    rw [div_le_iff₀ h₂]
    linarith only [mul_le_mul_of_nonneg_left
      (show 1/3 ≤ 1-s-t by linarith) (mul_nonneg hs ht)]
  exact ⟨log_nonneg (le_add_of_nonneg_right (by positivity)),by
    linarith only [hv,log_le_sub_one_of_pos (by positivity : 0 < 1+s*t/(1-s-t))]⟩

theorem phi_split (hs : 0 ≤ s) (hs' : s ≤ D) (hD : D ≤ 0.001)
    (ht : 0 ≤ t) (ht' : t ≤ 0.514) (a : Prop) (ha : ¬a → t ≤ D) :
    let w := if a then t else 0
    let m := if a then 0 else t
    0 ≤ phi s t + log (1-w)-m ∧
    phi s t + log (1-w)-m ≤ 3*s*t + 2*D*m := by
  intro w m
  have h := phi_cost hs (by linarith) ht ht'
  simp only [phi,sub_zero,div_one] at h
  by_cases hh : a
  · simp only [w,m,if_pos hh,phi]; constructor <;> linarith
  · have h₁ := insertion_mean_log_bounds ht ((ha hh).trans hD) zero_le_one le_rfl
    simp only [one_mul] at h₁
    simp only [w,m,if_neg hh,phi,sub_zero,log_one]
    constructor <;> linarith only [h.1,h.2,h₁.1,h₁.2,mul_le_mul_of_nonneg_right (ha hh) ht]

theorem self_log_cost (hs : 0 < s) (hs' : s ≤ D) (hD : D ≤ 0.001) :
    0 ≤ -log (1-s) ∧ -log (1-s) ≤ 2*D := by
  have h := insertion_mean_log_bounds hs.le (hs'.trans hD) zero_le_one le_rfl
  simp only [one_mul] at h
  constructor <;> nlinarith

theorem self_field_cost {d : ℕ} {β : ℝ} (r : Vacancy.Ready d β)
    (hs : 0 < s) (hs' : s ≤ power d (-β)) (hs₁ : s < 1) (hl : 0 < l) (hl' : l ≤ 1.05) :
    s*z l s ≤ 2*power d (-β)*L d := by
  let D := power d (-β)
  have hD : 0 < D := rpow_pos_of_pos r.hp _
  have he : log D = -β*L d := by rw [show D = (d:ℝ)^(-β) from rfl,log_rpow r.hp,L]
  have h₁ := log_le_sub_one_of_pos (div_pos hD hs)
  rw [log_div hD.ne' hs.ne',he] at h₁
  have h₂ := mul_le_mul_of_nonneg_left h₁ hs.le
  rw [mul_sub,mul_sub,mul_div_cancel₀ _ hs.ne'] at h₂
  have hp : 0 < 1-s := by linarith
  have h₃ := log_le_sub_one_of_pos (mul_pos hl hp)
  have h₄ : log (l*(1-s)) ≤ 0.05 := by
    linarith only [h₃,hl',mul_le_of_le_one_right hl.le (sub_le_self 1 hs.le)]
  unfold z
  rw [log_div (mul_pos hl hp).ne' hs.ne']
  have hL := r.hL
  have h₅ : β*L d ≤ L d := mul_le_of_le_one_left (by linarith) (by linarith [r.small])
  change s ≤ D at hs'
  change _ ≤ 2*D*L d
  linarith only [h₂,mul_le_mul_of_nonneg_left h₄ hs.le,mul_le_mul_of_nonneg_left h₅ hs.le,
    mul_le_mul_of_nonneg_right hs' (by linarith : 0 ≤ L d),
    mul_le_mul_of_nonneg_left hL hD.le,hs]
end
end Transition.Field
#print axioms Transition.Field.phi_split
#print axioms Transition.Field.self_field_cost


