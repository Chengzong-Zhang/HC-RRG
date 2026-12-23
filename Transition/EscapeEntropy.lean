import Transition.LayerReference

namespace Transition.EscapeMarks
noncomputable section
open Real Finset Classical
variable {n d m h y : ℕ}

def eps (d : ℕ) := exp (-0.202 * L d)

theorem entropy_Y (hd : 0 < d) (hL : 1000000 ≤ L d)
    (hy : eps d * N n d ≤ y) :
    (n.choose y:ℝ) ≤ exp (1.21*L d*y) := by
  refine (Relaxed.binomial_tilt n y (exp_pos (-1.202*L d))).trans ?_
  rw [exp_le_exp,log_exp]
  have he : (n:ℝ)*exp (-1.202*L d) = eps d * N n d := by
    rw [show -1.202*L d = -0.202*L d-L d by ring,exp_sub,
      show exp (L d) = (d:ℝ) from exp_log (by positivity)]
    unfold eps N
    ring
  rw [he]
  linarith only [hy,mul_le_mul_of_nonneg_right hL (Nat.cast_nonneg (α:=ℝ) y),
    Nat.cast_nonneg (α:=ℝ) y]

theorem entropy_H (hL : 1000000 ≤ L d)
    (hm : (m:ℝ) ≤ 2*L d*N n d) (hh : (h:ℝ) ≤ 3*y) (hy : eps d * N n d ≤ y) :
    (m.choose h:ℝ) ≤ exp (0.62*L d*y) := by
  refine (Relaxed.binomial_tilt m h (exp_pos (-0.206*L d))).trans ?_
  rw [exp_le_exp,log_exp]
  have hL' : 0 ≤ L d := by linarith
  have hN : 0 ≤ N n d := by unfold N; positivity
  have ha : exp (-0.004*L d) ≤ 0.001 := by
    rw [show -0.004*L d = -(0.004*L d) by ring,exp_neg,inv_eq_one_div,
      div_le_iff₀ (exp_pos _)]
    linarith [add_one_le_exp (0.004*L d)]
  have hb : exp (-0.206*L d) ≤ 0.001*eps d := by
    rw [show -0.206*L d = -0.004*L d+ -0.202*L d by ring,exp_add]
    exact mul_le_mul_of_nonneg_right ha (exp_nonneg _)
  have hc := mul_le_mul hm hb (exp_nonneg _) (by positivity)
  linarith only [hc,mul_le_mul_of_nonneg_left hy hL',mul_le_mul_of_nonneg_left hh hL']

theorem entropy_S (hn : 0 < n) (hd : 0 < d) {s : ℝ} (hs : Scale d s)
    (hL : 1000000 ≤ L d) (hN' : 1 ≤ exp (-0.33 * L d)*N n d)
    (hm : (m:ℝ) ≤ 2*L d*N n d)
    (hlo : (s - exp (-0.33*L d))*N n d - 1 ≤ m) (hy : eps d * N n d ≤ y) :
    (n.choose m:ℝ)*exp (-(m:ℝ)^2/(2*N n d)) ≤ exp (0.01*L d*y) := by
  refine (anchor_firstMoment m hn hd hs).trans (exp_le_exp.mpr ?_)
  have hN : 0 < N n d := by unfold N; positivity
  have hL' : 0 ≤ L d := by linarith
  have ha : exp (-0.128*L d) ≤ 0.001 := by
    rw [show -0.128*L d = -(0.128*L d) by ring,exp_neg,inv_eq_one_div,
      div_le_iff₀ (exp_pos _)]
    linarith [add_one_le_exp (0.128*L d)]
  have hb : exp (-0.33*L d) ≤ 0.001*eps d := by
    rw [show -0.33*L d = -0.128*L d+ -0.202*L d by ring,exp_add]
    exact mul_le_mul_of_nonneg_right ha (exp_nonneg _)
  have hc : N n d*(s-(m:ℝ)/N n d) ≤ 0.002*y := by
    rw [mul_sub,mul_div_cancel₀ _ hN.ne']
    linarith only [hlo,hN',hy,mul_le_mul_of_nonneg_right hb hN.le]
  have ht : (m:ℝ)/(2*N n d) ≤ L d :=
    (div_le_iff₀ (by positivity)).mpr (hm.trans_eq (by ring))
  have hu := mul_le_mul hc (by linarith : 1+(m:ℝ)/(2*N n d) ≤ 2*L d)
    (by positivity) (by positivity)
  linarith only [hu,mul_nonneg hL' (Nat.cast_nonneg (α:=ℝ) y)]

end
end Transition.EscapeMarks
#print axioms Transition.EscapeMarks.entropy_S
#print axioms Transition.EscapeMarks.entropy_H
#print axioms Transition.EscapeMarks.entropy_Y
