import Transition.RateRGrid
import Transition.GeometryVacancyInternal

namespace Transition.Vacancy
noncomputable section
open P8Hardcore Real Finset Classical
variable {n d : ℕ} {G : Graph n} {H : Finset (Fin n)}

theorem RReady.pos (r : RReady d) : 0 < d := by have := r.hd; omega

theorem RReady.log (r : RReady d) : 1 ≤ L d := by linarith [r.hl]

theorem r_internal_cut (r : RReady d) (hn : 0 < n)
    (hc : CriticalCut 1000 (1/2) d G) (hs : (H.card:ℝ) ≤ 5*N n d*L d^11) :
    cutCount G H H ≤ n*0.001 := by
  have hd := r.pos
  have hl : 0 ≤ L d := zero_le_one.trans r.log
  have h := (abs_le.mp (hc H H)).2
  have hp : 0 < N n d := by unfold N; positivity
  have hh := div_le_div_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _) hs 2) hp.le
  have he : (5*N n d*L d^11)^2/N n d = 25*N n d*L d^22 := by field_simp; ring
  rw [he,sq (H.card:ℝ)] at hh
  rw [show (1/2:ℝ)*H.card*H.card/N n d = (H.card:ℝ)*H.card/N n d/2 by ring,
    show (1/2:ℝ)⁻¹ = 2 by norm_num] at h
  have hm := mul_le_mul_of_nonneg_left r.hbig hp.le
  rw [show N n d*d = (n:ℝ) from div_mul_cancel₀ _ (by positivity : (d:ℝ) ≠ 0)] at hm
  linarith only [h,hh,mul_le_mul_of_nonneg_left hs hl,hm,
    mul_le_mul_of_nonneg_left (pow_le_pow_right₀ r.log (by decide : 12 ≤ 22)) hp.le,
    mul_nonneg hp.le (pow_nonneg hl 22)]

theorem r_size (r : RReady d) (hs : (H.card:ℝ) ≤ 5*N n d*L d^11) :
    (H.card:ℝ) ≤ rCap d*n ∧ (H.card:ℝ) ≤ 0.01*n ∧ (H.card:ℝ)*4*L d ≤ 0.001*n := by
  have h := hs.trans_eq (show 5*N n d*L d^11 = rCap d*n by unfold N rCap; ring)
  refine ⟨h,h.trans (mul_le_mul_of_nonneg_right (r_rates r).2.1 (Nat.cast_nonneg _)),?_⟩
  have hd : 0 < (d:ℝ) := by exact_mod_cast r.pos
  have hh : rCap d*4*L d ≤ 0.001 := by
    unfold rCap
    rw [div_mul_eq_mul_div,div_mul_eq_mul_div,div_le_iff₀ hd]
    linarith only [r.hbig,pow_le_pow_right₀ r.log (by decide : 12 ≤ 22),hd]
  have hl : 0 ≤ L d := zero_le_one.trans r.log
  linarith only [mul_le_mul_of_nonneg_right h hl,mul_le_mul_of_nonneg_right hh (Nat.cast_nonneg n)]

theorem r_error_dom (r : RReady d) :
    1/(d:ℝ)^2 ≤ rError d ∧ 1/(d:ℝ)^2 ≤ 0.001 := by
  have hd : 1 ≤ (d:ℝ) := by exact_mod_cast r.pos
  have h := one_div_le_one_div_of_le (by linarith : 0 < (d:ℝ))
    (le_self_pow₀ hd (by decide : (2:ℕ) ≠ 0))
  refine ⟨h.trans (div_le_div_of_nonneg_right (one_le_pow₀ r.log) (Nat.cast_nonneg _)),h.trans ?_⟩
  rw [div_le_iff₀ (by linarith : (0:ℝ) < d)]
  linarith only [r.hbig,one_le_pow₀ (n:=22) r.log]

theorem r_reference (r : RReady d) {a x : ℝ} (hx : 0 ≤ x) (ha : a ≤ 3*L d)
    (hl : a-0.002 ≤ d*x) (hu : d*x ≤ a+0.001) :
    0.9*exp (-a) ≤ (1-x)^d ∧ (1-x)^d ≤ 1.1*exp (-a) := by
  have hd : 0 < (d:ℝ) := by exact_mod_cast r.pos
  have hs := pow_le_pow_right₀ r.log (by decide : 2 ≤ 22)
  have hk := le_self_pow₀ r.log (by decide : (2:ℕ) ≠ 0)
  have hx' : x ≤ 1/2 := by
    apply le_of_mul_le_mul_left _ hd
    linarith only [hs,hk,r.hbig,hu,ha,r.hl]
  have hq : d*x ≤ 4*L d := by linarith [r.hl]
  have hq' : 2*d*x^2 ≤ 0.001 := by
    apply le_of_mul_le_mul_left _ hd
    linarith only [pow_le_pow_left₀ (mul_nonneg hd.le hx) hq 2,hs,r.hbig,hd]
  have h := product_mean_bounds (d:=d) hx hx'
  constructor
  · refine le_trans ?_ h.1
    have hh : 0.9 ≤ exp (-0.1) := by linarith [add_one_le_exp (-0.1)]
    exact (mul_le_mul_of_nonneg_right hh (exp_nonneg (-a))).trans (by
      rw [← exp_add,exp_le_exp]; linarith)
  · refine h.2.trans ?_
    have hh : exp 0.002 ≤ 1.1 := by
      rw [← neg_neg (0.002:ℝ),exp_neg,inv_le_iff_one_le_mul₀ (exp_pos _)]
      linarith [add_one_le_exp (-0.002)]
    exact le_trans (by rw [← exp_add,exp_le_exp]; linarith)
      (mul_le_mul_of_nonneg_right hh (exp_nonneg (-a)))

end
end Transition.Vacancy
#print axioms Transition.Vacancy.r_reference
