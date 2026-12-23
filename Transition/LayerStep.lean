import Transition.MovingWeight
namespace Transition
open Real Finset
noncomputable section
open Classical
variable {V : Type} [Fintype V] (G : SimpleGraph V) (S : Finset V) (σ : Bool)


def insertBase {V : Type} [Fintype V] (σ : Bool) (i : ℕ) (D η : ℝ) :=
  (1-5*η) * Fintype.card V * exp (-(if σ then (i:ℝ) else 0)/D)

def isBad (i : ℕ) (D η y : ℝ) (B : Finset V) :=
  insertSum G S σ B (exp y) <
    insertBase (V := V) σ i D η * exp (-theta y * (freeSites G S B).card/D)

def badMass (i : ℕ) (D η y : ℝ) :=
  ∑ B ∈ (layers G S σ i).filter (isBad G S σ i D η y),
    (1 + exp (y-1/D))^(freeSites G S B).card

theorem layer_step (i : ℕ) {D η : ℝ} (hd : 0 < D) (he : 0 ≤ 1-5*η) (y : ℝ) :
    insertBase (V := V) σ i D η * exp (-(S.card:ℝ)/(8*D^2)) *
      (H G S σ i (exp (y-1/D)) - badMass G S σ i D η y) ≤
    ((i:ℝ)+1) * H G S σ (i+1) (exp y) := by
  rw [last_insertion G S σ i (by positivity),badMass, sum_filter]
  unfold H
  rw [← sum_sub_distrib,mul_sum]
  refine sum_le_sum fun B _ => ?_
  by_cases hb : isBad G S σ i D η y B
  · rw [if_pos hb,sub_self,mul_zero]
    apply mul_nonneg (by positivity)
    exact sum_nonneg fun _ _ => by positivity
  rw [if_neg hb,sub_zero]
  unfold isBad at hb
  have h1 := le_of_not_gt hb
  have h2 := moving_weight y hd
    (show (freeSites G S B).card ≤ S.card from card_filter_le _ _)
  have hk : 0 ≤ insertBase (V := V) σ i D η := by unfold insertBase; positivity
  have h3 := mul_le_mul_of_nonneg_left h2 hk
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h1 (by positivity :
    0 ≤ (1+exp y)^(freeSites G S B).card))
  linarith

end
end Transition
