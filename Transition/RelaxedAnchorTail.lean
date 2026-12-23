import Transition.RelaxedAnchorAzuma
import Transition.RelaxedAnchorReach
namespace Transition.Relaxed
open Finset Equiv Equiv.Perm Real
noncomputable section
open Classical
variable {n d : ℕ} {E : Pairing n d → Prop} {t r : ℝ}

def pairAvg (F : Pairing n d → ℝ) := (∑ q, F q) / Fintype.card (Pairing n d)

theorem relabel_mgf {A X : Type} [Fintype A] [Fintype X]
    (u : X ≃ P8Hardcore.Pairing A) (p : X) (F : X → ℝ)
    (ht : 2*t ≤ 1)
    (hf : LipSwaps t (fun e : Perm A => F (u.symm (P8Hardcore.Pairing.relabel e (u p))))) :
    ((∑ q, exp (F q))/Fintype.card X) * ((∑ q, exp (-F q))/Fintype.card X) ≤
      exp (2*Fintype.card A * (2*t)^2) := by
  have h (G : X → ℝ) : ((∑ q, G q)/Fintype.card X) =
      (∑ e : Perm A, G (u.symm (P8Hardcore.Pairing.relabel e (u p)))) / Fintype.card (Perm A) := by
    rw [uniform_relabel (u p) (fun q => G (u.symm q)),Equiv.sum_comp,Fintype.card_congr u]
  rw [h (fun q => exp (F q)),h (fun q => exp (-F q))]
  exact perm_mgf_two hf ht

private theorem swap_other {A : Type} (a b : DecidableEq A) (x y : A) :
    @Equiv.swap A a x y = @Equiv.swap A b x y := by rw [Subsingleton.elim a b]

set_option maxHeartbeats 650000 in
theorem switch_mgf (hE : ∃ p, E p) (ht : 0 ≤ t) (hu : 2*t ≤ 1) :
    pairAvg (fun q => exp (t*switchDist hE q)) * pairAvg (fun q => exp (-(t*switchDist hE q))) ≤
      exp (8*(n:ℝ)*d*t^2) := by
  let p := hE.choose
  unfold pairAvg
  refine (relabel_mgf (pairingEquiv n d) p (fun q => t*(switchDist hE q:ℝ)) hu ?_).trans_eq ?_
  · intro e x y
    rw [swap_other _ (inferInstance : DecidableEq (Stub n d)) x y]
    change |t*(switchDist hE (relabelFn (swap x y * e) p):ℝ)-t*(switchDist hE (relabelFn e p):ℝ)| ≤ t
    rw [relabelFn_mul,← mul_sub,abs_mul,abs_of_nonneg ht]
    exact mul_le_of_le_one_right ht (switchDist_lip hE _ _ _)
  · rw [show Fintype.card (Stub n d)=n*d by simp,Nat.cast_mul]
    congr 1
    ring

theorem switch_tail (hE : ∃ p, E p) (ht : 0 ≤ t) (hu : 2*t ≤ 1) (r : ℝ) :
    uniformFunctionPairingProb n d (fun q => r ≤ (switchDist hE q:ℝ)) *
      uniformFunctionPairingProb n d E ≤ exp (8*(n:ℝ)*d*t^2-r*t) := by
  have he : uniformFunctionPairingProb n d E ≤ pairAvg (fun q => exp (-(t*switchDist hE q))) := by
    rw [pairingProb_as_mean,pairAvg]
    refine div_le_div_of_nonneg_right (sum_le_sum fun q _ => ?_) (Nat.cast_nonneg _)
    split
    · simp [switchDist_zero hE q ‹_›]
    · positivity
  have hr : uniformFunctionPairingProb n d (fun q => r ≤ (switchDist hE q:ℝ)) * exp (r*t) ≤
      pairAvg (fun q => exp (t*switchDist hE q)) := by
    rw [pairingProb_as_mean,pairAvg,div_mul_eq_mul_div,sum_mul]
    refine div_le_div_of_nonneg_right (sum_le_sum fun q _ => ?_) (Nat.cast_nonneg _)
    split
    · rw [one_mul,mul_comm r]
      exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ‹_› ht)
    · rw [zero_mul]; positivity
  rw [exp_sub,le_div_iff₀ (exp_pos _),mul_right_comm]
  exact (mul_le_mul hr he (by unfold uniformFunctionPairingProb; positivity)
    (by unfold pairAvg; positivity)).trans (switch_mgf hE ht hu)

end
end Transition.Relaxed
