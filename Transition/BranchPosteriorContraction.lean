import Transition.BranchPosteriorVariance
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

namespace Transition.BranchPosterior
open Classical P8Hardcore Finset Real
noncomputable section

variable {Ω : Type} [Fintype Ω]

theorem vacant_second_moment (μ W : Ω → ℝ) (hμ : IsProbability μ)
    {l q : ℝ} (hl : 0 ≤ l) (hq : mean μ W = q)
    (hW : ∀ x, 0 ≤ W x ∧ W x ≤ l/(1+l)) :
    mean μ (fun x => (1-W x)^2) ≤ 1-q-q/(1+l) := by
  let c := 1+1/(1+l)
  have hc : c = 2-l/(1+l) := by dsimp [c]; field_simp; ring
  have ht (x : Ω) : (1-W x)^2 ≤ 1-c*W x := by
    have he := mul_le_mul_of_nonneg_right (hW x).2 (hW x).1
    rw [hc]
    nlinarith only [he]
  have h := sum_le_sum (s := univ) fun x _ => mul_le_mul_of_nonneg_left (ht x) (hμ.1 x)
  have he : (∑ x, μ x*(1-c*W x)) = 1-c*q := by
    simp only [mul_sub,mul_one,sum_sub_distrib,mul_left_comm (μ _),← mul_sum,hμ.2]
    rw [← show mean μ W = ∑ x, μ x*W x from rfl,hq]
  rw [he] at h
  change mean μ (fun x => (1-W x)^2) ≤ _ at h
  refine h.trans_eq ?_
  dsimp [c]
  ring

/-- The coefficient in the reconstruction variance recursion. The same bound
handles small activity through its factor l and large branch mean through
the exponential factor. -/
theorem reconstruction_coefficient {b : ℕ} {l q m : ℝ}
    (hb : 1 ≤ b) (hl : 0 ≤ l) (hl' : l ≤ 2) (hq : 0 ≤ q)
    (hq' : q ≤ l/(1+l)) (hm : 0 ≤ m) (hm' : m ≤ 1-q-q/(1+l))
    (hfix : l*(1-q)^b*(1-q) = q) :
    (1-q)*l^2*b*m^(b-1) ≤ 3*exp (1/3)*l*((b:ℝ)*q)*exp (-(b:ℝ)*q/3) := by
  have hden : 0 < 1+l := by linarith
  have hq1 : q ≤ 2/3 := hq'.trans ((div_le_iff₀ hden).mpr (by linarith))
  have hq0 : 0 < 1-q := by linarith
  let x := q/((1+l)*(1-q))
  have hx : 0 ≤ x := by dsimp [x]; positivity
  have hxm : q/3 ≤ x :=
    div_le_div_of_nonneg_left hq (mul_pos hden hq0) (by
      have he := mul_le_mul_of_nonneg_left (show 1-q ≤ 1 by linarith) hden.le
      nlinarith only [he,hl'])
  have hm'' : m ≤ (1-q)*exp (-x) := by
    have he : (1-q)*(1-x) = 1-q-q/(1+l) := by
      dsimp [x]
      field_simp [hden.ne',hq0.ne'] <;> ring
    exact (hm'.trans_eq he.symm).trans
      (mul_le_mul_of_nonneg_left (one_sub_le_exp_neg x) hq0.le)
  have hpow := pow_le_pow_left₀ hm hm'' (b-1)
  have hb' := Nat.cast_sub (R := ℝ) hb
  have hex : -(x*((b-1:ℕ):ℝ)) ≤ 1/3-(b:ℝ)*q/3 := by
    rw [hb']
    have hb₀ : (1:ℝ) ≤ b := by exact_mod_cast hb
    have h := mul_le_mul_of_nonneg_right hxm (sub_nonneg.mpr hb₀)
    nlinarith only [h,hq1]
  have heq : ((1-q)*l^2*b) * ((1-q)*exp (-x))^(b-1) =
      (l/ (1-q))*((b:ℝ)*q)*exp (-(x*((b-1:ℕ):ℝ))) := by
    rw [mul_pow,← exp_nat_mul]
    have hpow' : (1-q)*(1-q)^(b-1) = (1-q)^b := by
      rw [mul_comm,← pow_succ,Nat.sub_add_cancel hb]
    have hqeq : l*(1-q)^b = q/(1-q) := (eq_div_iff hq0.ne').mpr hfix
    calc
      _ = l*(l*((1-q)*(1-q)^(b-1)))*b*exp (-(x*((b-1:ℕ):ℝ))) := by ring_nf
      _ = _ := by rw [hpow',hqeq]; ring
  refine ((mul_le_mul_of_nonneg_left hpow (by positivity : 0 ≤ (1-q)*l^2*(b:ℝ))).trans_eq heq).trans ?_
  have hdiv : l/(1-q) ≤ 3*l := (div_le_iff₀ hq0).mpr (by nlinarith only [mul_nonneg hl (show 0 ≤ 2-3*q by linarith)])
  have hprod := mul_le_mul hdiv (exp_le_exp.mpr hex) (exp_nonneg _) (by positivity : 0 ≤ 3*l)
  calc
    _ = (l/(1-q)*exp (-(x*((b-1:ℕ):ℝ))))*((b:ℝ)*q) := by ring
    _ ≤ (3*l*exp (1/3-(b:ℝ)*q/3))*((b:ℝ)*q) :=
      mul_le_mul_of_nonneg_right hprod (by positivity)
    _ = _ := by
      rw [exp_sub,show -(b:ℝ)*q/3 = -((b:ℝ)*q/3) by ring,exp_neg]
      ring

end
end Transition.BranchPosterior

#print axioms Transition.BranchPosterior.reconstruction_coefficient
