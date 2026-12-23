import Transition.EscapeMarkMoments

namespace Transition.EscapeMarks
open Classical Finset Vacancy Real
noncomputable section

variable {C : Type} [Fintype C] {d : ℕ}

def markFlag (P : C → Prop) (c : C) : ℝ := if P c then 1 else 0

theorem markCount_exponential (q : C → ℝ) (hq : ∑ c, q c = 1)
    (P : C → Prop) (t : ℝ) :
    Vacancy.expectation (C := Fin d → C) (colorWeight q)
      (fun g => exp (t*markSum (markFlag P) g)) =
      (1+(exp t-1)*Vacancy.expectation q (markFlag P))^d := by
  let w (c : C) := q c * exp (t*markFlag P c)
  have he (g : Fin d → C) :
      colorWeight q g * exp (t*markSum (markFlag P) g) = ∏ i, w (g i) := by
    unfold colorWeight markSum w
    rw [mul_sum,exp_sum,prod_mul_distrib]
  have hw : (∑ c, w c) = 1+(exp t-1)*Vacancy.expectation q (markFlag P) := by
    unfold Vacancy.expectation
    conv_rhs => arg 1; rw [← hq]
    rw [mul_sum,← sum_add_distrib]
    refine sum_congr rfl fun c _ => ?_
    by_cases h : P c <;> simp [w,markFlag,h] <;> ring
  unfold Vacancy.expectation
  rw [sum_congr rfl (fun g _ => he g), ← Fintype.prod_sum (fun _ : Fin d => w),hw]
  simp [Vacancy.expectation]

/-- An order-L mean for the number of nonblank slots gives an order-L²
second moment under the squared vacancy tilt. -/
theorem markCount_second (q : C → ℝ) (hq : P8Hardcore.IsProbability q)
    (P : C → Prop) {L K : ℝ} (hL : 1 ≤ L) (hK : 0 ≤ K)
    (hm : (d:ℝ)*Vacancy.expectation q (markFlag P) ≤ K*L) :
    Vacancy.expectation (C := Fin d → C) (colorWeight q)
      (fun g => (markSum (markFlag P) g)^2) ≤ 4*L^2*exp (exp 1*K) := by
  have hL₀ : 0 < L := zero_lt_one.trans_le hL
  have ht : 0 < 1/L := one_div_pos.mpr hL₀
  let p := Vacancy.expectation q (markFlag P)
  have hp : 0 ≤ p := sum_nonneg fun c _ => mul_nonneg (hq.1 c) (by unfold markFlag; split <;> norm_num)
  have hδ : 0 ≤ exp (1/L)-1 := sub_nonneg.mpr (one_le_exp_iff.mpr ht.le)
  have hδ' : exp (1/L)-1 ≤ exp 1/L := by
    obtain ⟨x,hx,he⟩ := exists_hasDerivAt_eq_slope exp exp ht
      (fun x _ => (hasDerivAt_exp x).continuousAt.continuousWithinAt)
      (fun x _ => hasDerivAt_exp x)
    rw [eq_div_iff (by linarith : 1/L-(0:ℝ) ≠ 0), exp_zero, sub_zero] at he
    have hxl := hx.2.le.trans (div_le_self zero_le_one hL)
    exact he.symm.trans_le ((mul_le_mul_of_nonneg_right (exp_le_exp.mpr hxl) ht.le).trans_eq (by ring))
  have hh (g : Fin d → C) : (markSum (markFlag P) g)^2 ≤
      4*L^2*exp ((1/L)*markSum (markFlag P) g) := by
    let x := markSum (markFlag P) g
    have hx : 0 ≤ x := sum_nonneg fun i _ => by unfold markFlag; split <;> norm_num
    have hs : x/(2*L) ≤ exp (x/(2*L)) := by linarith [add_one_le_exp (x/(2*L))]
    have hs' := pow_le_pow_left₀ (div_nonneg hx (by positivity)) hs 2
    rw [← exp_nat_mul, Nat.cast_ofNat, div_pow] at hs'
    have hs'' := (div_le_iff₀ (show 0 < (2*L)^2 by positivity)).mp hs'
    rw [show (2:ℝ)*(x/(2*L)) = (1/L)*x by field_simp [hL₀.ne'] <;> ring] at hs''
    exact hs''.trans_eq (by ring)
  refine le_trans (sum_le_sum fun g _ => mul_le_mul_of_nonneg_left (hh g)
    (show 0 ≤ colorWeight q g from prod_nonneg fun _ _ => hq.1 _)) ?_
  have hf :
      (∑ g : Fin d → C, colorWeight q g * (4*L^2*exp ((1/L)*markSum (markFlag P) g))) =
        4*L^2*Vacancy.expectation (C := Fin d → C) (colorWeight q)
          (fun g => exp ((1/L)*markSum (markFlag P) g)) := by
    unfold Vacancy.expectation
    rw [mul_sum]
    exact sum_congr rfl fun g _ => by ring
  rw [hf,markCount_exponential q hq.2 P]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have hb : 0 ≤ 1+(exp (1/L)-1)*p := by positivity
  refine (pow_le_pow_left₀ hb (by simpa only [add_comm] using add_one_le_exp ((exp (1/L)-1)*p)) d).trans ?_
  rw [← exp_nat_mul,exp_le_exp]
  have hp' : 0 ≤ (d:ℝ)*p := mul_nonneg (Nat.cast_nonneg d) hp
  have hs := mul_le_mul hδ' hm hp' (show 0 ≤ exp 1/L by positivity)
  have hcancel : exp 1/L*(K*L) = exp 1*K := by field_simp [hL₀.ne'] <;> ring
  linarith only [hs,hcancel]

end
end Transition.EscapeMarks

#print axioms Transition.EscapeMarks.markCount_second
