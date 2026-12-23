import Transition.RelaxedLowerGraph
namespace Transition.Relaxed
open Real Filter Finset P8Hardcore
noncomputable section
open Classical
variable {n d i j m : ℕ} {σ : Bool} {J η y a s δ E R ρ : ℝ}

theorem lost_expectation (hη : 0 ≤ η)
    (hf : FiberEstimate n d m i σ η (a+((i:ℝ)+1)/N n d) R) :
    (∑ p : Transition.Pairing n d, lost σ m i η a p) / Fintype.card (Transition.Pairing n d) ≤
      exp (-(N n d*R)) *
        ((∑ p : Transition.Pairing n d, pairingLayerMass σ m i (exp (a+i/N n d)) p) /
          Fintype.card (Transition.Pairing n d)) := by
  let y := a+((i:ℝ)+1)/N n d
  exact bad_layer_expectation σ m i (w:=exp (a+i/N n d)) (β:=(1+exp y)⁻¹)
    (fun _ B => firstGood B σ η) (insertionLevel σ i η y)
    (by positivity) (by positivity) hη (exp_nonneg _)
    (fun _ _ h _ x z v => (hf _ _ h _ x z ((admissibleExterior_iff _ _ _ _).mp v)).1)
    (fun _ _ h _ x z v => (hf _ _ h _ x z ((admissibleExterior_iff _ _ _ _).mp v)).2)

theorem lost_markov (hd : 0 < d) (hL : 100000000 ≤ L d) (hs : Scale d s)
    (hδ : 0 < δ) (hη : 0 ≤ η) (hE : 2*δ*(1+L d)+ρ+E ≤ R)
    (hr : Ready n d δ δ) (he : Even (n*d))
    (hm : m = ⌊(s-δ)*N n d⌋₊)
    (hf : FiberEstimate n d m i σ η (a+((i:ℝ)+1)/N n d) R) :
    uniformFunctionPairingProb n d (fun p => exp (-(N n d*ρ))*refAt n d m i σ a ≤
      lost σ m i η a p) ≤ ((n:ℝ)*d+1)^4*exp (-(N n d*E)) := by
  have hn := hr.1
  have hp : 0 < N n d := by unfold N; positivity
  have hn' : 1 ≤ N n d*δ := by
    have h := hr.2.1
    linarith [Real.log_nonneg (show 1 ≤ (n:ℝ) by exact_mod_cast hn)]
  have ht := anchor_rate hd hL hs hp hδ.le hn' hm
  have h : (s-(m:ℝ)/N n d)*(1+(m:ℝ)/(2*N n d)) ≤ -ρ-E+R := by linarith
  have h1 := (lost_expectation hη hf).trans (mul_le_mul_of_nonneg_left
    (layer_reference_expectation σ m i (a:=a) hn hd he hs) (exp_nonneg _))
  rw [← mul_neg]
  refine pair_markov _ (fun _ => lost_nonneg _) (refAt_pos hn σ a) (h1.trans ?_)
  rw [← mul_assoc, mul_left_comm (exp (-(N n d*R))) (((n:ℝ)*d+1)^4),← exp_add,mul_assoc (N n d)]
  refine mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (exp_le_exp.mpr ?_) (by positivity)) (refAt_pos hn σ _).le
  linarith [mul_le_mul_of_nonneg_left h hp.le]
end
end Transition.Relaxed
