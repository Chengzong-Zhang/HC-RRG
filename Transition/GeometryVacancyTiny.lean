import Transition.GeometryVacancyRates

namespace Transition.Vacancy
noncomputable section
open Real Filter
variable {d : ℕ} {β a : ℝ}

def tiny (d : ℕ) (β : ℝ) := power d (-β/2)

structure Ready (d : ℕ) (β : ℝ) : Prop where
  degree : 2 ≤ d
  logbig : 100000000 ≤ L d
  pos : 0 < β
  small : β ≤ 0.001
  margin : 100000*L d^2 < power d β
  negligible : tiny d β ≤ 0.0001

theorem ready_eventually (hβ : 0 < β) (hu : β ≤ 0.001) : ∀ᶠ d in atTop, Ready d β := by
  filter_upwards [eventually_ge_atTop 2,large_degree,slack hβ,
      (neg_power_limit (by positivity : 0 < β/2)).eventually
      (gt_mem_nhds (by norm_num : (0:ℝ) < 0.0001))] with d hd hL hs ht
  refine ⟨hd,hL.2,hβ,hu,hs,?_⟩
  simpa only [tiny,neg_div] using (le_of_lt ht)

namespace Ready

variable (r : Ready d β)
include r

theorem hd : 0 < d := by have := r.degree; omega

theorem one : (1:ℝ) ≤ d := by exact_mod_cast r.hd

theorem hp : (0:ℝ) < d := by linarith [r.one]

theorem hL : 1 ≤ L d := by linarith [r.logbig]

theorem ht : 0 < tiny d β := rpow_pos_of_pos r.hp _

theorem allowance (ha : 0 ≤ a) (ha' : a ≤ β) :
    100000*L d^2*power d (-1+a) ≤ tiny d β := by
  refine (mul_le_mul_of_nonneg_right r.margin.le
    (rpow_nonneg (Nat.cast_nonneg d) _)).trans ?_
  unfold tiny power
  rw [← rpow_add r.hp]
  exact rpow_le_rpow_of_exponent_le r.one (by linarith [r.small])

theorem loss : 42000*L d^2/d ≤ tiny d β := by
  have h := r.allowance le_rfl r.pos.le
  rw [add_zero,power,rpow_neg r.hp.le,rpow_one] at h
  rw [div_eq_mul_inv]
  linarith only [h,r.ht]

theorem cap_bound (ha : 0 ≤ a) (ha' : a ≤ β) :
    0 ≤ cap d a ∧ cap d a ≤ tiny d β ∧ 4*L d*cap d a ≤ tiny d β := by
  have h := r.allowance ha ha'
  have hl := r.hL
  have hp : 0 ≤ power d (-1+a) := rpow_nonneg (Nat.cast_nonneg d) _
  have h₂ : L d ≤ L d^2 := by nlinarith
  unfold cap
  exact ⟨by positivity,by linarith only [h,r.ht,mul_le_mul_of_nonneg_right h₂ hp],
    by linarith only [h,r.ht]⟩

theorem small_round : 3/(d:ℝ)^2 ≤ tiny d β := by
  have h := one_div_le_one_div_of_le r.hp (le_self_pow₀ r.one (by decide : (2:ℕ) ≠ 0))
  have h₁ := div_le_div_of_nonneg_right (one_le_pow₀ r.hL : 1 ≤ L d^2) r.hp.le
  have h₂ := r.loss
  simp only [div_eq_mul_inv] at h h₁ h₂ ⊢
  linarith only [h,h₁,h₂,r.ht]

theorem cap0 : cap d 0 = 10*L d/d := by
  simp only [cap,add_zero,power,rpow_neg r.hp.le,rpow_one,div_eq_mul_inv]

theorem cap_normal (n : ℕ) : cap d 0*n = 10*N n d*L d := by
  rw [r.cap0,N]
  ring

theorem upper_power : power d (-1-β) ≤ tiny d β * power d (-1-β/4) := by
  unfold tiny power
  rw [← rpow_add r.hp]
  exact rpow_le_rpow_of_exponent_le r.one (by linarith [r.pos])

end Ready

theorem small_exp {x : ℝ} (hx : 0 ≤ x) (hu : x ≤ 1/2) :
    exp x ≤ 1+2*x := by
  have h := one_sub_le_exp_neg x
  rw [exp_neg,le_inv_comm₀ (by linarith) (exp_pos _)] at h
  refine h.trans ?_
  rw [inv_le_iff_one_le_mul₀ (by linarith : 0 < 1-x)]
  linarith only [mul_le_mul_of_nonneg_left hu hx]

end
end Transition.Vacancy
#print axioms Transition.Vacancy.ready_eventually
#print axioms Transition.Vacancy.Ready.loss
