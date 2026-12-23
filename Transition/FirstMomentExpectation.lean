import Transition.FirstMomentRoot
import Transition.RelaxedAnchorEntropy

namespace Transition.Relaxed

noncomputable section
open Real
set_option maxHeartbeats 1000000

/-- Stirling approximation to the genuine pairing-model first moment,
with an explicit error uniform in the admissible set size. -/
theorem firstMoment_log_error {n d m : ℕ} (hn : 0 < n) (hd : 0 < d)
    (he : Even (n*d)) (hm : 2*m < n) :
    |Real.log (anchorMean n d m) - n*firstMomentRate d ((m:ℝ)/n)| ≤
      4*(1+Real.log ((n:ℝ)*d)) := by
  let p := (m:ℝ)/n
  have hmc : m ≤ n := by omega
  have hn' : 0 < (n:ℝ) := Nat.cast_pos.mpr hn
  have hd' : 0 < (d:ℝ) := Nat.cast_pos.mpr hd
  have hp : 2*p < 1 := by
    unfold p
    rw [← mul_div_assoc, div_lt_one hn']
    exact_mod_cast hm
  have hnmp : (m:ℝ) = n*p := by unfold p; field_simp
  have hcomp : ((n-m:ℕ):ℝ) = n*(1-p) := by
    rw [Nat.cast_sub hmc]
    linarith [hnmp]
  have hbin := choose_main hmc (le_refl n) hn
  have hb :
      factMain n - factMain m - factMain (n-m) =
        n * (-p*Real.log p - (1-p)*Real.log (1-p)) := by
    rw [fact_density hn hnmp, fact_density hn hcomp]
    unfold factMain xlog
    rw [hnmp,hcomp]
    ring
  have hs := cost_exact (Nat.mul_pos hn hd) he hp
    (m := d*m) (by push_cast; rw [hnmp]; ring)
  have hrew : n*d-d*m = d*(n-m) := by rw [Nat.mul_sub_left_distrib, Nat.mul_comm d n]
  rw [hrew] at hs
  have hf (i : ℕ) : 0 < (i.factorial:ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos i)
  have hf₁ := hf (d*(n-m))
  have hf₂ := hf (n*d/2)
  have hf₃ := hf (n*d/2-d*m)
  have hf₄ := hf (n*d)
  rw [anchor_mean_eq he hm.le,
    Real.log_mul (Nat.cast_ne_zero.mpr (Nat.choose_pos hmc).ne') (by positivity),
    Real.log_div (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity),
    Real.log_mul hf₁.ne' hf₂.ne',
    Real.log_mul hf₃.ne' hf₄.ne', Real.log_pow]
  have hlog : Real.log n ≤ Real.log ((n:ℝ)*d) :=
    Real.log_le_log hn' (by
      have hd₁ : (1:ℝ) ≤ d := by exact_mod_cast hd
      exact le_mul_of_one_le_right hn'.le hd₁)
  have ha := fact_small (show d*(n-m) ≤ n*d by rw [← hrew]; exact Nat.sub_le _ _)
    (Nat.mul_pos hn hd)
  have h₁ := fact_small (Nat.div_le_self (n*d) 2) (Nat.mul_pos hn hd)
  have h₂ := fact_small ((Nat.sub_le (n*d/2) (d*m)).trans (Nat.div_le_self (n*d) 2))
    (Nat.mul_pos hn hd)
  have h₃ := fact_small (le_refl (n*d)) (Nat.mul_pos hn hd)
  simp only [Nat.cast_mul] at hs ha h₁ h₂ h₃
  rw [hb, abs_le] at hbin
  change |Real.log (n.choose m) + (Real.log (d*(n-m)).factorial +
      Real.log (n*d/2:ℕ).factorial + (d*m:ℕ)*Real.log 2 -
      (Real.log (n*d/2-d*m:ℕ).factorial + Real.log (n*d).factorial)) -
      n*firstMomentRate d p| ≤ _
  simp only [Nat.cast_mul]
  unfold firstMomentRate
  rw [abs_le]
  constructor <;> linarith only
    [hs, ha.1, ha.2, h₁.1, h₁.2, h₂.1, h₂.2, h₃.1, h₃.2, hbin.1, hbin.2, hlog]


/-- Uniform estimate for x=m/N. Taking x comparable to L gives the printed
O(N L³/d) + O_d(log n) with no lower cutoff on the positive density. -/
theorem firstMoment_leading_error {n d m : ℕ} (hn : 0 < n) (hd : 0 < d)
    (he : Even (n*d)) (hm : 0 < m) (hu : (m:ℝ)/n ≤ 1/10) :
    let x := m / N n d
    |Real.log (anchorMean n d m) - N n d * firstMomentLeading d x| ≤
      4*(1+Real.log ((n:ℝ)*d)) + N n d * ((x^2+3*x^3)/d) := by
  intro x
  have hn' : 0 < (n:ℝ) := by positivity
  have hd' : 0 < (d:ℝ) := by positivity
  have hN : 0 < N n d := by unfold N; positivity
  have hx : 0 < x := by unfold x; positivity
  have hm' : 2*m < n := by
    have h := (div_le_iff₀ hn').mp hu
    exact_mod_cast (show 2*(m:ℝ) < n by linarith only [h,hn'])
  have hp : x / d = (m:ℝ)/n := by unfold x N; field_simp; ring
  have hs := firstMomentRate_bounds hd hx (hp.le.trans hu)
  rw [hp] at hs
  have ht : |n * firstMomentRate d ((m:ℝ)/n) - N n d * firstMomentLeading d x| ≤
      N n d * ((x^2+3*x^3)/d) := by
    have heq : (n:ℝ) = N n d * d := by unfold N; rw [div_mul_cancel₀ _ hd'.ne']
    rw [show n * firstMomentRate d ((m:ℝ)/n) = N n d * (d * firstMomentRate d ((m:ℝ)/n))
      by rw [← mul_assoc, ← heq],← mul_sub,abs_mul,abs_of_pos hN]
    apply mul_le_mul_of_nonneg_left _ hN.le
    rw [abs_le]
    constructor
    · linarith only [hs.1]
    exact (sub_nonpos.mpr hs.2).trans (by positivity)
  exact (abs_sub_le _ _ _).trans (add_le_add (firstMoment_log_error hn hd he hm') ht)
end
end Transition.Relaxed

#print axioms Transition.Relaxed.firstMoment_log_error
#print axioms Transition.Relaxed.firstMoment_leading_error




