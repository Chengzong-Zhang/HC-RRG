import Transition.RelaxedAnchorFactorial
import Transition.RelaxedAvoidance
import Transition.LayerProbability
namespace Transition.Relaxed
open Finset P8Hardcore Real
noncomputable section
open Classical
variable {n d m : ℕ}

theorem avoid_probability_exact (S : Finset (Fin n))
    (he : Even (n*d)) (hs : 2*S.card ≤ n) :
    uniformFunctionPairingProb n d (noInternalPairs S) =
      (((d*(n-S.card)).factorial:ℝ) * (n*d/2).factorial * 2^(d*S.card)) /
        (((n*d/2-d*S.card).factorial:ℝ)*(n*d).factorial) := by
  let U : Finset (Stub n d) := S ×ˢ univ
  let e : {p : Transition.Pairing n d // noInternalPairs S p} ≃
      P8Hardcore.Pairing.Avoiders U := (pairingEquiv n d).subtypeEquiv (by
    intro p
    simp only [P8Hardcore.Pairing.avoids,U,mem_product,mem_univ,and_true,pairingEquiv_apply]
    rfl)
  rw [as_card,Nat.card_congr e,Nat.card_congr (pairingEquiv n d)]
  let t := n*d/2
  let k := d*S.card
  have h1 : 2*t = n*d := by unfold t; obtain ⟨z,hz⟩ := he; omega
  have h2 : Fintype.card (Stub n d) = 2*t := by rw [h1]; simp
  have h3 : k ≤ t := by
    have ht := Nat.mul_le_mul_right d hs
    rw [mul_assoc, mul_comm S.card d] at ht
    unfold k
    omega
  have h4 : U.card = k := by simp [U,k,mul_comm]
  have h5 : 2*t-k = d*(n-S.card) := by rw [h1,Nat.mul_sub,mul_comm n d]
  let Q := Nat.card (P8Hardcore.Pairing.Avoiders U)
  let P := Nat.card (P8Hardcore.Pairing (Stub n d))
  have h6 : Q*(t-k).factorial*2^(t-k) = (d*(n-S.card)).factorial := by
    rw [← h5]
    exact P8Hardcore.Pairing.avoiding_factorial t k U h2 h3 h4
  have h7 : P*t.factorial*2^t = (n*d).factorial := by
    rw [← h1]
    exact P8Hardcore.Pairing.pair_factorial t h2
  have hp : 0 < P := by
    apply Nat.pos_of_ne_zero
    intro hp0
    have hp' := Nat.factorial_pos (n*d)
    rw [hp0,zero_mul,zero_mul] at h7
    omega
  have hz : Q*((t-k).factorial*(n*d).factorial) =
      ((d*(n-S.card)).factorial*t.factorial*2^k)*P := by
    rw [← h6,← h7]
    calc
      _ = Q*((t-k).factorial*(P*t.factorial*(2^(t-k)*2^k))) := by
        rw [← pow_add,Nat.sub_add_cancel h3]
      _ = _ := by ring
  have ho : 0 < ((t-k).factorial:ℝ) * (n*d).factorial :=
    mul_pos (Nat.cast_pos.mpr (Nat.factorial_pos _)) (Nat.cast_pos.mpr (Nat.factorial_pos _))
  rw [div_eq_div_iff (Nat.cast_pos.mpr hp).ne' ho.ne']
  exact_mod_cast hz

def anchorMean (n d m : ℕ) :=
  (∑ p : Transition.Pairing n d,
    ∑ S ∈ powersetCard m univ, if noInternalPairs S p then (1:ℝ) else 0) /
      Fintype.card (Transition.Pairing n d)

theorem anchor_mean_eq (he : Even (n*d)) (hm : 2*m ≤ n) :
    anchorMean n d m = (n.choose m:ℝ) *
      ((((d*(n-m)).factorial:ℝ) * (n*d/2).factorial * 2^(d*m)) /
        (((n*d/2-d*m).factorial:ℝ)*(n*d).factorial)) := by
  rw [anchorMean,sum_comm,sum_div]
  simp only [← pairingProb_as_mean]
  have hc : (powersetCard m (univ : Finset (Fin n))).card = n.choose m := by simp
  rw [← hc,← nsmul_eq_mul,← sum_const]
  refine sum_congr rfl fun S hS => ?_
  rw [← (mem_powersetCard.mp hS).2]
  exact avoid_probability_exact S he (by rwa [(mem_powersetCard.mp hS).2])
end
end Transition.Relaxed
