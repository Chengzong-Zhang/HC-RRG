import Transition.GeometryLargeRate
import Transition.JointCounts
import Transition.RelaxedUnion
import Transition.GeometryWitness
import Transition.Implications

namespace Transition
open Real Filter Finset
noncomputable section
open Classical
variable {n d k j : ℕ}

def expandTilt (n d k : ℕ) := Real.log ((n:ℝ)/((d:ℝ)*k))

theorem expandTilt_large {η : ℝ} (hη : 0 < η) :
    ∀ᶠ d in atTop, ∀ n k : ℕ, 0 < n → 0 < k →
      (k:ℝ) ≤ 3*n*power d (-1-η) → 1000 ≤ expandTilt n d k := by
  have ht := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [large_degree,ht.eventually (eventually_ge_atTop (1003/η))]
    with d hd hl n k hn hk hk'
  have hd' : 0 < (d:ℝ) := Nat.cast_pos.mpr hd.1
  have hn' : 0 < (n:ℝ) := by positivity
  have hk₀ : 0 < (k:ℝ) := by positivity
  have hh := Real.log_le_log hk₀ hk'
  have hm := (div_le_iff₀ hη).mp (show 1003/η ≤ Real.log d from hl)
  unfold power at hh
  rw [Real.log_mul (by positivity) (by positivity),Real.log_mul (by norm_num) hn'.ne',
    Real.log_rpow hd'] at hh
  rw [expandTilt,Real.log_div hn'.ne' (by positivity),Real.log_mul hd'.ne' hk₀.ne']
  linarith only [hh,hm,Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<3)]

theorem expand_exponent {b k d j : ℝ} (hb : 1000 ≤ b) (hk : 1 ≤ k)
    (hd : 10000 ≤ d) (hj : j ≤ 0.95*d*k) :
    k+k*(b+Real.log d) + (d*k+j*b) + (j-b*(0.99*d*k)) ≤
      -10*(b+Real.log d+Real.log k) := by
  have hk₀ : 0 < k := by linarith
  have hd₀ : 0 < d := by linarith
  have hb₀ : 0 < b := by linarith
  have hdk : d ≤ d*k := le_mul_of_one_le_right hd₀.le hk
  have hbk : b ≤ b*k := le_mul_of_one_le_right hb₀.le hk
  have hlog := Real.log_le_sub_one_of_pos hd₀
  have hlogk := Real.log_le_sub_one_of_pos hk₀
  have h₁ := mul_le_mul_of_nonneg_right hd hk₀.le
  have h₂ := mul_le_mul_of_nonneg_right hb (mul_pos hd₀ hk₀).le
  have h₃ := mul_le_mul_of_nonneg_right h₁ hb₀.le
  linarith only [hj,hlog,hlogk,mul_le_mul_of_nonneg_right hlog hk₀.le,
    mul_le_mul_of_nonneg_right hj hb₀.le,hdk,hbk,h₁,h₂,h₃,hk₀]

def expandLogProb (n d k j : ℕ) :=
  (exp (expandTilt n d k)-1)*k*j/N n d - expandTilt n d k*(0.99*d*k)

theorem expand_count_rate (hn : 0 < n) (hd : 10000 ≤ d) (hk : 0 < k)
    (hb : 1000 ≤ expandTilt n d k) (hj : (j:ℝ) ≤ 0.95*d*k) :
    (n.choose k:ℝ)*n.choose j*exp (expandLogProb n d k j) ≤ 1/(n:ℝ)^10 := by
  let b := expandTilt n d k
  change 1000 ≤ b at hb
  have hn' : 0 < (n:ℝ) := by positivity
  have hd' : (10000:ℝ) ≤ d := by exact_mod_cast hd
  have hd₀ : 0 < (d:ℝ) := by linarith
  have hk₀ : 0 < (k:ℝ) := by positivity
  have hN : 0 < N n d := by unfold N; positivity
  have he : exp b*((k:ℝ)*j)/N n d = j := by
    unfold b expandTilt N
    rw [Real.exp_log (by positivity)]
    field_simp
    ring
  have hem : (exp b-1)*(k:ℝ)*j/N n d ≤ j := by
    rw [mul_assoc]
    exact (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
      (sub_le_self _ zero_le_one) (by positivity)) hN.le).trans_eq he
  have h₁ : -Real.log ((d:ℝ)*k/n) = b := by
    rw [← Real.log_inv,inv_div]
    rfl
  have h₂ : -Real.log ((k:ℝ)/n) = b+Real.log d := by
    unfold b expandTilt
    rw [Real.log_div hk₀.ne' hn'.ne',Real.log_div hn'.ne' (by positivity),
      Real.log_mul hd₀.ne' hk₀.ne']
    ring
  have h₃ : Real.log n = b+Real.log d+Real.log k := by
    unfold b expandTilt
    rw [Real.log_div hn'.ne' (by positivity),Real.log_mul hd₀.ne' hk₀.ne']
    ring
  refine (mul_le_mul_of_nonneg_right (mul_le_mul
    (Relaxed.binomial_tilt n k (div_pos hk₀ hn'))
    (Relaxed.binomial_tilt n j (div_pos (mul_pos hd₀ hk₀) hn'))
    (Nat.cast_nonneg _) (exp_pos _).le) (exp_pos _).le).trans ?_
  rw [← exp_add,← exp_add,mul_div_cancel₀ _ hn'.ne',mul_div_cancel₀ _ hn'.ne',
    show 1/(n:ℝ)^10 = exp (-(10*Real.log n)) by rw [exp_neg,
      show (10:ℝ)=(10:ℕ) by norm_num,exp_nat_mul,Real.exp_log hn',one_div],exp_le_exp,h₃]
  unfold expandLogProb
  change _ + ((exp b-1)*k*j/N n d - b*(0.99*d*k)) ≤ _
  linarith only [hem,congrArg ((j:ℝ)*·) h₁,congrArg ((k:ℝ)*·) h₂,
    expand_exponent hb (by exact_mod_cast hk : (1:ℝ) ≤ k) hd' hj]

end
end Transition
#print axioms Transition.expand_count_rate

