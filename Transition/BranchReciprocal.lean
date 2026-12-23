import Transition.BranchProductTrace
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace Transition.BranchTrace
open Classical Finset P8Hardcore
noncomputable section

def meanBin (m : ℕ) (q : ℝ) (f : ℕ → ℝ) := ∑ j ∈ range (m+1), binomialMass m q j * f j

variable {q : ℝ}

theorem mass_nonneg (m j : ℕ) (hq : 0 ≤ q) (hh : q ≤ 1) :
    0 ≤ binomialMass m q j := by
  have h : 0 ≤ 1-q := sub_nonneg.mpr hh
  unfold binomialMass
  positivity

theorem meanBin_mono (m : ℕ) (hq : 0 ≤ q) (hh : q ≤ 1) {f g : ℕ → ℝ}
    (h : ∀ j, f j ≤ g j) : meanBin m q f ≤ meanBin m q g :=
  sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (h j) (mass_nonneg _ _ hq hh)

theorem meanBin_linear (m : ℕ) (q a b : ℝ) (f g : ℕ → ℝ) :
    meanBin m q (fun j => a*f j + b*g j) = a*meanBin m q f+b*meanBin m q g := by
  simp only [meanBin,mul_sum,← sum_add_distrib]
  exact sum_congr rfl (fun j _ => by ring)

theorem meanBin_next (m : ℕ) (q : ℝ) (f : ℕ → ℝ) :
    meanBin (m+1) q f = (1-q)*meanBin m q f + q*meanBin m q (fun j => f (j+1)) := by
  let F := fun j => binomialMass m q j * f j
  have hx : F (m+1) = 0 := by simp [F,binomialMass]
  have h0 : binomialMass (m+1) q 0 * f 0 = (1-q)*F 0 := by
    simp [F,binomialMass,pow_succ]; ring
  have h1 (j : ℕ) (hj : j ∈ range (m+1)) :
      binomialMass (m+1) q (j+1) * f (j+1) =
        (1-q)*F (j+1) + q*(binomialMass m q j*f (j+1)) := by
    unfold F binomialMass
    rw [Nat.choose_succ_succ',Nat.cast_add,Nat.add_sub_add_right,pow_succ q]
    by_cases h : j = m
    · subst j
      simp
      ring
    · have h' := mem_range.mp hj
      rw [show m-j=m-(j+1)+1 by omega,pow_succ (1-q)]
      ring
  have hs : (∑ j ∈ range (m+1), F j) = ∑ j ∈ range (m+1+1), F j := by
    rw [sum_range_succ _ (m+1),hx,add_zero]
  unfold meanBin
  rw [sum_range_succ' _ (m+1),h0,sum_congr rfl h1,sum_add_distrib,← mul_sum,← mul_sum]
  rw [show (∑ j ∈ range (m+1), binomialMass m q j*f j) = _ from hs,sum_range_succ' F (m+1)]
  ring

theorem mass_shift (m j : ℕ) (q : ℝ) :
    ((m:ℝ)+1)*q*binomialMass m q j = ((j:ℝ)+1)*binomialMass (m+1) q (j+1) := by
  have hc : ((m:ℝ)+1)*m.choose j = ((m+1).choose (j+1):ℝ)*(j+1) := by
    exact_mod_cast Nat.succ_mul_choose_eq m j
  unfold binomialMass
  rw [Nat.add_sub_add_right,pow_succ]
  linear_combination q^j*q*(1-q)^(m-j)*hc

theorem binomial_shift_bound (m : ℕ) (hq : 0 < q) (hh : q ≤ 1)
    (f : ℕ → ℝ) (hf : 0 ≤ f 0) :
    ((m:ℝ)+1)*q*meanBin m q (fun j => f (j+1)/(j+1)) ≤ meanBin (m+1) q f := by
  unfold meanBin
  rw [sum_range_succ' _ (m+1),mul_sum]
  apply le_add_of_le_of_nonneg _ (mul_nonneg (mass_nonneg _ _ hq.le hh) hf)
  refine sum_le_sum fun j _ => le_of_eq ?_
  rw [← mul_assoc,mass_shift,mul_comm ((j:ℝ)+1),mul_assoc,mul_div_cancel₀ _ (by positivity)]

theorem inverse_first (m : ℕ) (hq : 0 < q) (hh : q ≤ 1) :
    meanBin m q (fun j => 1/(j+1)) ≤ 1/(((m:ℝ)+1)*q) := by
  rw [le_div_iff₀' (by positivity)]
  simpa only [meanBin,mul_one,binomialMass_sum] using
    binomial_shift_bound m hq hh (fun _ => 1) zero_le_one

theorem inverse_second (m : ℕ) (hq : 0 < q) (hh : q ≤ 1) :
    meanBin m q (fun j => 1/((j+1)*(j+2))) ≤ 1/(((m:ℝ)+1)*q)^2 := by
  have h := (binomial_shift_bound m hq hh (fun j => 1/(j+1)) (by simp)).trans
    (inverse_first (m+1) hq hh)
  simp only [Nat.cast_add,Nat.cast_one,div_div,add_assoc,one_add_one_eq_two] at h
  have ha : ((m:ℝ)+1)*q ≤ ((m:ℝ)+2)*q :=
    mul_le_mul_of_nonneg_right (by linarith) hq.le
  rw [sq,← div_div,le_div_iff₀' (by positivity)]
  refine le_trans (le_of_eq ?_) (h.trans (one_div_le_one_div_of_le (by positivity) ha))
  simp only [mul_comm ((_ : ℝ)+2) ((_ : ℝ)+1)]

end
end Transition.BranchTrace
