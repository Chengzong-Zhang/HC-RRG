import Transition.RelaxedAnchorRelative
namespace Transition.Relaxed
open Finset Real
noncomputable section
open Classical
variable {n m k : ℕ}

def xlog (x : ℝ) := x*Real.log x

def overlapCost (p t : ℝ) :=
  xlog t + 2*xlog (p-t) + xlog (1-2*p+t) - 2*xlog p - 2*xlog (1-p)

theorem fact_density (hn : 0 < n) {p : ℝ} (hk : (k:ℝ) = n*p) :
    factMain k = (n:ℝ)*xlog p + k*(Real.log n - 1) := by
  by_cases hk0 : k = 0
  · have h : p = 0 := (mul_eq_zero.mp (by rw [← hk,hk0,Nat.cast_zero] : (n:ℝ)*p=0)).resolve_left
      (by positivity)
    simp [xlog,factMain,hk0,h]
  have hp : 0 < p := pos_of_mul_pos_right (hk ▸ (by positivity : 0 < (k:ℝ))) (by positivity)
  rw [fact_expand (by positivity) hp hk,xlog,hk]
  ring

theorem choose_main (hk : k ≤ m) (hm : m ≤ n) (hn : 0 < n) :
    |Real.log (m.choose k) - (factMain m-factMain k-factMain (m-k))| ≤
    2*(1+Real.log n) := by
  have hc := Nat.choose_mul_factorial_mul_factorial hk
  have h := congrArg (fun t : ℕ => Real.log t) hc
  have hp : 0 < (m.choose k : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hk)
  have hf (i : ℕ) : 0 < (i.factorial:ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
  simp only [Nat.cast_mul,Real.log_mul (mul_pos hp (hf _)).ne' (hf _).ne',
    Real.log_mul hp.ne' (hf _).ne'] at h
  have h1 := fact_small hm hn
  have h2 := fact_small (hk.trans hm) hn
  have h3 := fact_small ((Nat.sub_le m k).trans hm) hn
  rw [abs_le]
  constructor <;> linarith

theorem overlap_main (hn : 0 < n) (hm : 2*m ≤ n) (hk : k ≤ m) :
    let p := (m:ℝ)/n
    let t := (k:ℝ)/n
    (factMain m-factMain k-factMain (m-k)) +
      (factMain (n-m)-factMain (m-k)-factMain (n-m-(m-k))) -
      (factMain n-factMain m-factMain (n-m)) = -(n:ℝ)*overlapCost p t := by
  intro p t
  have hp : (m:ℝ) = n*p := (mul_div_cancel₀ _ (by positivity : (n:ℝ) ≠ 0)).symm
  have ht : (k:ℝ) = n*t := (mul_div_cancel₀ _ (by positivity : (n:ℝ) ≠ 0)).symm
  have h1 : ((m-k:ℕ):ℝ) = (n:ℝ)*(p-t) := by rw [Nat.cast_sub hk]; linarith
  have h2 : ((n-m:ℕ):ℝ) = (n:ℝ)*(1-p) := by rw [Nat.cast_sub (by omega)]; linarith
  have h3 : ((n-m-(m-k):ℕ):ℝ) = (n:ℝ)*(1-2*p+t) := by
    rw [Nat.cast_sub (by omega),h2,h1]
    ring
  rw [fact_density hn hp,fact_density hn ht,fact_density hn h1,fact_density hn h2,
    fact_density hn h3,h1,h2,h3,hp,ht]
  unfold factMain overlapCost
  ring

theorem overlap_count (hn : 0 < n) (hm : 2*m ≤ n) (hk : k ≤ m) :
    (m.choose k:ℝ)*(n-m).choose (m-k) ≤ (n.choose m:ℝ) *
      exp (6*(1+Real.log n)-(n:ℝ)*overlapCost (m/n) (k/n)) := by
  have h0 : m ≤ n := by omega
  have h1 : m-k ≤ n-m := by omega
  have h2 : 0 < (m.choose k:ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hk)
  have h3 : 0 < ((n-m).choose (m-k):ℝ) := Nat.cast_pos.mpr (Nat.choose_pos h1)
  have h4 : 0 < (n.choose m:ℝ) := Nat.cast_pos.mpr (Nat.choose_pos h0)
  rw [← Real.log_le_log_iff (by positivity) (by positivity),
    Real.log_mul h2.ne' h3.ne',Real.log_mul h4.ne' (by positivity),Real.log_exp]
  linarith [(abs_le.mp (choose_main hk h0 hn)).2,(abs_le.mp (choose_main h1 (by omega) hn)).2,
    (abs_le.mp (choose_main h0 le_rfl hn)).1,overlap_main hn hm hk]
end
end Transition.Relaxed
