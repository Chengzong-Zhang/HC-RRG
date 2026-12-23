import Transition.RelaxedAnchorJoint
namespace Transition.Relaxed
open Finset Real
noncomputable section
open Classical
variable {p t : ℝ}

def edgeCost (p : ℝ) := (1-p)*Real.log (1-p)-(1-2*p)/2*Real.log (1-2*p)

theorem tilt_log (hp : 2*p < 1) (t : ℝ) :
    Real.log (((1-p)^4+(t-p^2)^2)/(1-2*p)^2)/2 -
      2*p*Real.log ((1-p)/(1-2*p)) ≤
      2*edgeCost p + (t-p^2)^2/(2*(1-p)^4) := by
  have h1 : 0 < 1-p := by linarith
  have h2 : 0 < 1-2*p := by linarith
  have he : (1-p)^4+(t-p^2)^2 = (1-p)^4*(1+(t-p^2)^2/(1-p)^4) := by
    field_simp
  have h := Real.log_le_sub_one_of_pos (show 0 < 1+(t-p^2)^2/(1-p)^4 by positivity)
  rw [Real.log_div (by positivity) (by positivity),Real.log_div h1.ne' h2.ne',
    he,Real.log_mul (by positivity) (by positivity),Real.log_pow,Real.log_pow,
    show (t-p^2)^2/(2*(1-p)^4) = ((t-p^2)^2/(1-p)^4)/2 by rw [div_div,mul_comm (2:ℝ)]]
  unfold edgeCost
  push_cast
  linarith

theorem joint_exponent {n d : ℕ} (hn : 0 < n) (hd : 0 < d) (he : Even (n*d))
    (S T : Finset (Fin n)) (hst : T.card = S.card) (hm : 2*S.card < n) :
    let p := (S.card:ℝ)/n
    let t := ((S ∩ T).card:ℝ)/n
    uniformFunctionPairingProb n d (jointAnchor S T) ≤
      ((n:ℝ)*d+1)^4 * exp ((n:ℝ)*d*(2*edgeCost p + (t-p^2)^2/(2*(1-p)^4))) := by
  intro p t
  have hp : 2*p < 1 := by
    rw [show 2*p = 2*(S.card:ℝ)/n by unfold p; ring,div_lt_one (by positivity)]
    exact_mod_cast hm
  have h1 : 0 < 1-p := by linarith
  have h2 : 0 < 1-2*p := by linarith
  have hz : 0 < (1-p)/(1-2*p) := by positivity
  have h3 : ((n*d/2:ℕ):ℝ) = (n:ℝ)*d/2 := by
    rw [Nat.cast_div (even_iff_two_dvd.mp he) (by norm_num),Nat.cast_mul,Nat.cast_ofNat]
  have h4 : ((2*S.card*d:ℕ):ℝ) = n*d*(2*p) := by
    push_cast
    unfold p
    field_simp
    ring
  apply le_of_mul_le_mul_right _ (pow_pos hz (2*S.card*d))
  refine (joint_tilted hn hd he S T hst hm).trans ?_
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  let F := ((1-p)^4+(t-p^2)^2)/(1-2*p)^2
  change F^(n*d/2) ≤ _
  have hf : 0 < F := by unfold F; positivity
  rw [← Real.log_le_log_iff (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity),Real.log_exp,Real.log_pow,Real.log_pow,h3,h4]
  have hx := mul_le_mul_of_nonneg_left (tilt_log hp t) (show 0 ≤ (n:ℝ)*d by positivity)
  unfold F
  linarith
end
end Transition.Relaxed
