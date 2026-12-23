import Transition.EscapeBirthTail
import Transition.EscapeRestRoot
import Transition.EscapeVolume

namespace Transition.EscapeMarks
noncomputable section
open Real Finset Classical Filter
variable {n d k : ℕ}

def z (d : ℕ) := exp (-0.21*L d)
def base (d : ℕ) := exp (-0.02*L d)
def lossRate (d : ℕ) := 10*L d^2/d

structure BirthDegree (d : ℕ) : Prop where
  hd : 0 < d
  hL : 100000000 ≤ L d
  hdL : 3*L d/d ≤ 0.0007
  small : z d ≤ 0.1
  free : 44*L d^2/d ≤ z d
  mass : 2*L d/d ≤ z d*base d
  gain : 40*L d*z d ≤ eps d
  risk : 40*L d^2*scoreVar (L d) ≤ exp (0.03*L d)

theorem log_comp (k : ℕ) {a C : ℝ} (ha : 0 < a) (hC : 0 < C) :
    ∀ᶠ d in atTop, C*L d^k ≤ exp (a*L d) := by
  have h := (isLittleO_log_rpow_rpow_atTop k ha).def (one_div_pos.mpr hC)
  filter_upwards [large_degree,tendsto_natCast_atTop_atTop.eventually h] with d hd ht
  have hL : 0 < L d := by linarith [hd.2]
  have hd' := Nat.cast_pos (α:=ℝ) |>.mpr hd.1
  change Norm.norm (L d^(k:ℝ)) ≤ 1/C * Norm.norm ((d:ℝ)^a) at ht
  rw [rpow_natCast,norm_of_nonneg (pow_nonneg hL.le k),norm_of_nonneg (rpow_nonneg hd'.le _),
    rpow_def_of_pos hd',mul_comm (log _),one_div,← div_eq_inv_mul,le_div_iff₀ hC] at ht
  rw [mul_comm C]
  exact ht

theorem birth_degree : ∀ᶠ d in atTop, BirthDegree d := by
  let C := 40*(8*exp (exp 1*8)+2)
  filter_upwards [large_degree,insertion_degree_budget,
    log_comp 2 (a:=0.79) (C:=44) (by norm_num) (by norm_num),
    log_comp 1 (a:=0.77) (C:=2) (by norm_num) (by norm_num),
    log_comp 1 (a:=0.008) (C:=40) (by norm_num) (by norm_num),
    log_comp 4 (a:=0.03) (C:=C) (by norm_num) (by unfold C; positivity)]
    with d hd h₀ hf hm hg hr
  have hl : 1 ≤ L d := h₀.2.1
  have hd' := Nat.cast_pos (α:=ℝ) |>.mpr hd.1
  have he : (d:ℝ) = exp (L d) := (exp_log hd').symm
  refine ⟨hd.1,hd.2,h₀.2.2.1,?_,?_,?_,?_,?_⟩
  · unfold z
    rw [show -0.21*L d = -(0.21*L d) by ring,exp_neg,inv_eq_one_div,
      div_le_iff₀ (exp_pos _)]
    linarith [add_one_le_exp (0.21*L d),hd.2]
  · rw [div_le_iff₀ hd',z,he,← exp_add,show -0.21*L d+L d = 0.79*L d by ring]
    exact hf
  · rw [div_le_iff₀ hd',z,base,he,← exp_add,← exp_add,
      show -0.21*L d+ -0.02*L d+L d = 0.77*L d by ring]
    simpa only [pow_one] using hm
  · rw [z,eps,← le_div_iff₀ (exp_pos _),← exp_sub,
      show -0.202*L d- -0.21*L d = 0.008*L d by ring]
    simpa only [pow_one] using hg
  · refine le_trans ?_ hr
    unfold C scoreVar
    linarith only [pow_le_pow_right₀ hl (show 2 ≤ (4:ℕ) by omega)]

theorem BirthDegree.risk_pay (r : BirthDegree d) :
    lossRate d ≤ base d/2*birthRate d (z d) := by
  have hd' := Nat.cast_pos (α:=ℝ) |>.mpr r.hd
  have hV : 0 < scoreVar (L d) := by unfold scoreVar; positivity
  have h : 40*L d^2*scoreVar (L d)*exp (0.53*L d) ≤ base d*z d^2*d := by
    refine (mul_le_mul_of_nonneg_right r.risk (exp_nonneg _)).trans_eq ?_
    unfold base z
    rw [show (d:ℝ) = exp (L d) from (exp_log hd').symm,
      ← exp_nat_mul,Nat.cast_ofNat,← exp_add,← exp_add,← exp_add]
    congr 1
    ring
  unfold lossRate birthRate
  field_simp
  rw [div_le_div_iff₀ hd' (by positivity)]
  linarith only [h]

theorem BirthDegree.head_pay (r : BirthDegree d) :
    lossRate d ≤ base d/2 * (z d)^2 / 8 := by
  refine r.risk_pay.trans ?_
  rw [mul_div_assoc]
  apply mul_le_mul_of_nonneg_left _ (by unfold base; positivity)
  unfold birthRate
  have hl : 1 ≤ L d := by linarith [r.hL]
  have hv : 4 ≤ scoreVar (L d) := by
    unfold scoreVar
    have hx := one_le_exp_iff.mpr (show 0 ≤ exp 1*8 by positivity)
    linarith only [one_le_pow₀ hl (n:=2),mul_le_mul_of_nonneg_left hx (sq_nonneg (L d))]
  have he := one_le_exp_iff.mpr (show 0 ≤ 0.53*L d by linarith)
  exact div_le_div_of_nonneg_left (sq_nonneg _) (by norm_num)
    (by linarith only [mul_le_mul he hv (by norm_num) (exp_nonneg _)])


end
end Transition.EscapeMarks
#print axioms Transition.EscapeMarks.birth_degree
#print axioms Transition.EscapeMarks.BirthDegree.risk_pay
