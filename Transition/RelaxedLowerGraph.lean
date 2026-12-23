import Transition.RelaxedLowerFamily
import Transition.RelaxedFiber
import Transition.LayerBadMoment

namespace Transition.Relaxed
open Real Filter Finset P8Hardcore
noncomputable section
open Classical
variable {n d i j m : ℕ} {σ : Bool} {J η y a : ℝ}

def lost (σ : Bool) (m i : ℕ) (η a : ℝ) (p : Transition.Pairing n d) :=
  let y := a+((i:ℝ)+1)/N n d
  pairingBadLayerMass σ m i (exp (a+i/N n d)) ((1+exp y)⁻¹)
    (fun _ B => firstGood B σ η) (insertionLevel σ i η y) p

theorem term_nonneg (S B : Finset (Fin n)) (p : Transition.Pairing n d)
    (w : ℝ) (hw : 0 ≤ w) (β : ℝ) (good : Record n d → Prop) (level : Record n d → ℝ) :
    0 ≤ layerBadTerm S B σ w β good level p := by
  unfold layerBadTerm layerTerm
  split_ifs <;> positivity

theorem lost_nonneg (p : Transition.Pairing n d) : 0 ≤ lost σ m i η a p :=
  sum_nonneg fun _ _ => term_nonneg _ _ _ _ (exp_nonneg _) _ _ _

theorem enough_first (p : SimpleFunctionPairing n d) (S B : Finset (Fin n))
    (hf : Enough (graphOfPairing p).val d J η) (hi : (B.card:ℝ) ≤ J*N n d)
    (he : σ = true → noInternalPairs B p.val) :
    firstGood B σ η (observe S B σ p.val) := by
  cases σ
  · exact fun h => Bool.false_ne_true h |>.elim
  · exact (enough_iff p S B).mpr (hf B hi ((noInternalPairs_graph p B).mp (he rfl)))

set_option maxHeartbeats 1000000 in
theorem bad_simple (p : SimpleFunctionPairing n d) (S : State (graphOfPairing p).val)
    (σ : Bool) (a : ℝ) (hm : S.val.card = m) (hi : (i:ℝ) ≤ J*N n d)
    (hf : Enough (graphOfPairing p).val d J η) :
    badMass (graphOfPairing p).val S.val σ i (N n d) η (a+((i:ℝ)+1)/N n d) ≤
      lost σ m i η a p.val := by
  let y := a+((i:ℝ)+1)/N n d
  let G := (graphOfPairing p).val
  let w := exp (a+i/N n d)
  let β := (1+exp y)⁻¹
  let g (X : Finset (Fin n) × Finset (Fin n)) :=
    layerBadTerm X.1 X.2 σ w β (firstGood X.2 σ η)
      (insertionLevel σ i η y X.1 X.2) p.val
  rw [badMass,sum_filter]
  refine pair_sum_bound p S σ hm
    (fun B => if isBad G S.val σ i (N n d) η y B then
      (1+exp (y-1/N n d))^(freeSites G S.val B).card else 0)
    g (fun X => term_nonneg _ _ _ _ (exp_nonneg _) _ _ _) ?_
  intro B hB hd hn he
  dsimp only
  split_ifs with h
  · have hgood := enough_first p S.val B hf (by rwa [hB]) he
    have hbad : insertionSum S.val B σ p.val β ≤
        insertionLevel σ i η y S.val B (observe S.val B σ p.val) := by
      unfold β insertionLevel
      rw [insertionSum_graph,residual_eq,← freeSites_eq_remaining]
      exact (show insertSum G S.val σ B (exp y) < _ from h).le
    have hw : exp (y-1/N n d) = w := by unfold y w; congr 1; ring
    dsimp only [g,layerBadTerm]
    rw [if_pos ⟨hgood,hbad⟩,layerTerm,if_pos ⟨hn,he⟩,hw]
    unfold G
    rw [freeSites_eq_remaining]
  · exact term_nonneg _ _ _ _ (exp_nonneg _) _ _ _
end
end Transition.Relaxed
