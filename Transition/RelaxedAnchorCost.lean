import Transition.RelaxedAnchorExponent
import Transition.RelaxedAnchorMean
import Transition.RelaxedStirling
namespace Transition.Relaxed
open Finset Real
noncomputable section
open Classical
variable {n d m : ℕ}

def factMain (m : ℕ) := (m:ℝ)*Real.log m - m

theorem fact_small (hm : m ≤ n) (hn : 0 < n) :
    factMain m ≤ Real.log m.factorial ∧ Real.log m.factorial ≤ factMain m + (1+Real.log n) := by
  have h : Real.log m ≤ Real.log n := by
    by_cases hm0 : m = 0
    · rw [hm0,Nat.cast_zero,Real.log_zero]; exact Real.log_nonneg (by exact_mod_cast hn)
    exact Real.log_le_log (by positivity) (Nat.cast_le.mpr hm)
  unfold factMain
  constructor <;> linarith [factorial_cost m]

theorem fact_expand {q X : ℝ} (hx : 0 < X) (hq : 0 < q) (h : (m:ℝ) = X*q) :
    factMain m = X*q*(Real.log X + Real.log q - 1) := by
  unfold factMain
  rw [h,Real.log_mul hx.ne' hq.ne']
  ring

theorem cost_exact {p : ℝ} (hn : 0 < n) (he : Even n)
    (hp : 2*p < 1) (hm : (m:ℝ) = n*p) :
    factMain (n-m) + factMain (n/2) + m*Real.log 2 -
      factMain (n/2-m) - factMain n = n*edgeCost p := by
  have ha : 0 < 1-p := by linarith
  have hb : 0 < 1-2*p := by linarith
  have hn' : 0 < (n:ℝ) := by positivity
  have he' : ((n/2:ℕ):ℝ) = (n:ℝ)/2 := by
    rw [Nat.cast_div (even_iff_two_dvd.mp he) (by norm_num),Nat.cast_ofNat]
  have hmn : m ≤ n/2 := by
    apply Nat.cast_le (α:=ℝ) |>.mp
    rw [he',hm]
    linarith [mul_lt_mul_of_pos_left hp hn']
  have hh : ((n-m:ℕ):ℝ) = (n:ℝ)*(1-p) := by rw [Nat.cast_sub (by omega),hm]; ring
  have hw : ((n/2-m:ℕ):ℝ) = (n:ℝ)/2*(1-2*p) := by rw [Nat.cast_sub hmn,he',hm]; ring
  rw [fact_expand hn' ha hh,fact_expand (by positivity) hb hw]
  unfold factMain edgeCost
  rw [he',Real.log_div hn'.ne' (by norm_num),hm]
  ring

theorem probability_lower {p : ℝ} (hn : 0 < n) (he : Even n)
    (hp : 2*p < 1) (hm : (m:ℝ) = n*p) :
    exp ((n:ℝ)*edgeCost p - 2*(1+Real.log n)) ≤
      (((n-m).factorial:ℝ) * (n/2).factorial * 2^m) /
        (((n/2-m).factorial:ℝ)*n.factorial) := by
  have hf (k : ℕ) : 0 < (k.factorial:ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos k)
  have h1 := hf (n-m)
  have h2 := hf (n/2)
  have h3 := hf (n/2-m)
  have h4 := hf n
  rw [← Real.le_log_iff_exp_le (by positivity),
    Real.log_div (by positivity) (by positivity),Real.log_mul (by positivity) (by positivity),
    Real.log_mul h1.ne' h2.ne',Real.log_mul h3.ne' h4.ne',Real.log_pow,← cost_exact hn he hp hm]
  linarith [(fact_small (Nat.sub_le n m) hn).1,
    (fact_small (Nat.div_le_self n 2) hn).1,
    (fact_small ((Nat.sub_le (n/2) m).trans (Nat.div_le_self n 2)) hn).2,
    (fact_small (le_refl n) hn).2]
end
end Transition.Relaxed
