import Transition.RelaxedAnchorTail
import Transition.RelaxedAnchorSurvive
import Transition.RelaxedAnchorPoly
namespace Transition.Relaxed
open Real Finset Filter
noncomputable section
open Classical
variable {n d m : ℕ} {a ε : ℝ}

theorem witness_of_prob {E : Pairing n d → Prop}
    (h : 0 < uniformFunctionPairingProb n d E) : ∃ p, E p := by
  by_contra! hh
  have h0 : uniformFunctionPairingProb n d E = 0 := by simp [pairingProb_as_mean,hh]
  exact h.ne' h0

def farAnchor (m : ℕ) (a : ℝ) (q : Pairing n d) :=
  ∀ k, Reach (fun p => 0 < anchorCount m p) q k → a*n ≤ (k:ℝ)

theorem far_prob (hn : 0 < n) (hd : 0 < d) (he : Even (n*d)) (h : RateScale d ((m:ℝ)/n))
    (ha : 0 < a) (ha' : a ≤ 1) :
    uniformFunctionPairingProb n d (farAnchor m a) ≤
      momentPoly n d m * exp (-(a^2/(32*d))*n) := by
  have hD : (1:ℝ) ≤ d := by exact_mod_cast hd
  have hP := momentPoly_pos n d m
  have hw := anchor_existence hn hd he h
  have hE := witness_of_prob ((one_div_pos.mpr hP).trans_le hw)
  let t := a/(16*d)
  have ht : 2*t ≤ 1 := by
    rw [show 2*t = a/(8*d) by unfold t; ring,div_le_one (by positivity)]
    linarith
  have hh := switch_tail hE (show 0 ≤ t by unfold t; positivity) ht (a*n)
  have hx : uniformFunctionPairingProb n d (farAnchor m a) * (1/momentPoly n d m) ≤
      exp (8*(n:ℝ)*d*t^2-a*n*t) := by
    exact (mul_le_mul (pairingProb_mono (fun q hq => hq _ (switchDist_reach hE q))) hw
      (by positivity) (by unfold uniformFunctionPairingProb; positivity)).trans hh
  rw [← mul_div_assoc,mul_one,div_le_iff₀ hP,mul_comm (exp _)] at hx
  rw [show 8*(n:ℝ)*d*t^2-a*n*t = -(a^2/(32*d))*n by unfold t; field_simp; ring] at hx
  exact hx

theorem anchor_move_whp (hd : 0 < d) (m b : ℕ → ℕ) (ha : 0 < a) (ha' : a ≤ 1)
    (h : ∀ᶠ n : ℕ in atTop,
      RateScale d ((m n:ℝ)/n) ∧ (b n:ℝ)+4*(a*n) ≤ m n) :
    P8Hardcore.WithHighProbabilityDegree d fun n G =>
      ∃ S : P8Hardcore.State G, S.val.card = b n := by
  apply function_pairing_whp d _ (fun n p => (b n:ℝ)+4*(a*n) > m n ∨ farAnchor (m n) a p)
  · intro n p hf
    by_cases h0 : (b n:ℝ)+4*(a*n) > m n
    · exact Or.inl h0
    right
    intro k hk
    by_contra! ht
    have h1 : (b n:ℝ)+4*k ≤ m n := by linarith
    exact hf (anchor_survives p hk (by exact_mod_cast h1))
  · intro ε hε
    filter_upwards [h,eventually_gt_atTop (0:ℕ),moment_decay hd
      (by positivity : 0 < a^2/(32*d)) hε] with n hh hn hε' he
    have hm := density_half hn hh.1
    refine (pairingProb_mono (test':=farAnchor (d:=d) (n:=n) (m n) a) (fun p hp => hp.resolve_left (not_lt.mpr hh.2))).trans ?_
    exact (far_prob hn hd he hh.1 ha ha').trans (hε' _ (by omega))
end
end Transition.Relaxed
