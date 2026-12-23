import Transition.GeometryLargeRate
import Transition.RelaxedUnion
import Transition.LayerProbability

namespace Transition
open Real Filter Finset
noncomputable section
open Classical
variable {n d : ℕ}

theorem cut_tail_equiv {A B : Type} [Fintype A] [Fintype B]
    (e : B ≃ P8Hardcore.Pairing A) (Y : P8Hardcore.Pairing A → ℝ) (z : ℝ) :
    (∑ p : B, if z < |Y (e p)| then (1:ℝ) else 0)/Fintype.card B =
      P8Hardcore.Pairing.uniformPairingTail Y z := by
  rw [Fintype.card_congr e,sum_div]
  apply Fintype.sum_equiv e
  intro i
  unfold P8Hardcore.Pairing.uniformPairingMass
  split <;> simp

def cutLargeBad (d : ℕ) (t : ℝ) (S T : Finset (Fin n)) (p : Pairing n d) :=
  cutRadius n d S.card T.card t <
    |P8Hardcore.Pairing.pairingCut (pairingEquiv n d p) S T -
        cutCenter n d S.card T.card (S ∩ T).card|

theorem cut_large_tail {t : ℝ} (ht : 0 < t) (ht' : t ≤ 1) (hL : 1 ≤ L d)
    (hnd : 1 < n*d) (he : Even (n*d)) (S T : Finset (Fin n))
    (hsize : 0 < (S.card:ℝ)+T.card) :
    uniformFunctionPairingProb n d (cutLargeBad d t S T) ≤
      4*exp (-(7*(L d*((S.card:ℝ)+T.card)))) := by
  let z := cutRadius n d S.card T.card t
  have hm : 0 ≤ cutMean n d S.card T.card := by unfold cutMean; positivity
  have hl : 0 < L d := by linarith
  have hz : 0 < z := by unfold z cutRadius; positivity
  let Y := fun p : P8Hardcore.Pairing (Stub n d) =>
    P8Hardcore.Pairing.pairingCut p S T - cutCenter n d S.card T.card (S ∩ T).card
  rw [pairingProb_as_mean]
  refine (cut_tail_equiv (pairingEquiv n d) Y z).le.trans ?_
  refine (P8Hardcore.Pairing.pairing_cut_bernstein hnd he S T z hz).trans ?_
  have hr := cut_bernstein_rate hm (mul_pos hl hsize) ht ht'
  rw [← mul_assoc 900] at hr
  exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr (neg_le_neg hr)) (by norm_num)

end
end Transition
#print axioms Transition.cut_large_tail

