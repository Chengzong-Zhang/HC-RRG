import Transition.RelaxedAnchorCost
namespace Transition.Relaxed
open Finset Real
noncomputable section
open Classical
variable {n d : ℕ}

theorem avoid_edge_lower (hn : 0 < n) (hd : 0 < d) (he : Even (n*d))
    (S : Finset (Fin n)) (hm : 2*S.card < n) :
    exp ((n:ℝ)*d*edgeCost (S.card/n)-2*(1+Real.log ((n:ℝ)*d))) ≤
    uniformFunctionPairingProb n d (noInternalPairs S) := by
  rw [avoid_probability_exact S he hm.le]
  have h1 : 2*((S.card:ℝ)/n) < 1 := by
    rw [← mul_div_assoc,div_lt_one (by positivity)]
    exact_mod_cast hm
  have h2 : ((d*S.card:ℕ):ℝ) = ((n*d:ℕ):ℝ)*((S.card:ℝ)/n) := by
    push_cast
    field_simp <;> ring
  have h := probability_lower (Nat.mul_pos hn hd) he h1 h2
  rw [Nat.cast_mul,show n*d-d*S.card = d*(n-S.card) by rw [Nat.mul_sub,mul_comm n d]] at h
  exact h

def pairCorrection (p t : ℝ) := (t-p^2)^2/(2*(1-p)^4)

theorem joint_relative (hn : 0 < n) (hd : 0 < d) (he : Even (n*d))
    (S T : Finset (Fin n)) (hst : T.card = S.card) (hm : 2*S.card < n) :
    let p := (S.card:ℝ)/n
    let t := ((S ∩ T).card:ℝ)/n
    uniformFunctionPairingProb n d (jointAnchor S T) ≤
      ((n:ℝ)*d+1)^4 * exp (4*(1+Real.log ((n:ℝ)*d))) *
        exp ((n:ℝ)*d*pairCorrection p t) *
        uniformFunctionPairingProb n d (noInternalPairs S)^2 := by
  intro p t
  have h0 := avoid_edge_lower hn hd he S hm
  refine (joint_exponent hn hd he S T hst hm).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (exp_nonneg _) h0 2) (by positivity))
  rw [sq (exp _),mul_assoc _ (exp _) (exp _),mul_assoc _ (_*_) (exp _*exp _),
    ← exp_add,← exp_add,← exp_add]
  exact le_of_eq (congrArg (((n:ℝ)*d+1)^4 * ·)
    (congrArg exp (by unfold p t pairCorrection; ring)))
end
end Transition.Relaxed
