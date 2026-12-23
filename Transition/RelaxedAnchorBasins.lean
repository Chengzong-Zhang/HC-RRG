import Transition.RelaxedAnchorTruncate
import Transition.Strip
namespace Transition.Relaxed
open Finset P8Hardcore
noncomputable section
open Classical
variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) (S U : State G)
variable {R : ℝ}

def wideBasin (R : ℝ) (X : State G) :=
  ((X.val \ S.val).card:ℝ) ≤ R ∧ (S.val.card:ℝ)/4 < (X.val ∩ S.val).card

omit [Fintype V] in
theorem wide_disjoint (hS : 20*(S.val ∩ U.val).card < S.val.card)
    (hR : R ≤ (S.val.card:ℝ)/5) (X : State G) :
    wideBasin G S R X → ¬wideBasin G U R X := by
  intro h1 h2
  have hs : X.val ∩ S.val ⊆ (S.val ∩ U.val) ∪ (X.val \ U.val) := by
    intro i
    simp only [mem_inter,mem_union,mem_sdiff]
    tauto
  have hc : ((X.val ∩ S.val).card:ℝ) ≤ (S.val ∩ U.val).card + ((X.val \ U.val).card:ℝ) := by
    exact_mod_cast (card_le_card hs).trans (card_union_le _ _)
  have ht : 20*((S.val ∩ U.val).card:ℝ) < S.val.card := by exact_mod_cast hS
  linarith only [hc,ht,hR,h1.2,h2.1]

theorem wide_smaller (hS : 20*(S.val ∩ U.val).card < S.val.card)
    (hR : R ≤ (S.val.card:ℝ)/5) {μ : State G → ℝ} (hμ : IsProbability μ) :
    Transition.mass μ (wideBasin G S R) ≤ 1/2 ∨
    Transition.mass μ (wideBasin G U R) ≤ 1/2 := by
  have h : Transition.mass μ (wideBasin G S R) + Transition.mass μ (wideBasin G U R) ≤ 1 := by
    refine le_trans ?_ hμ.2.le
    rw [Transition.mass,Transition.mass,mean,mean,← sum_add_distrib]
    refine sum_le_sum fun X _ => ?_
    rw [← mul_add]
    apply mul_le_of_le_one_right (hμ.1 X)
    by_cases hx : wideBasin G S R X
    · rw [if_pos hx,if_neg (wide_disjoint G S U hS hR X hx)]
      norm_num
    · rw [if_neg hx]
      split <;> norm_num
  by_cases hs : Transition.mass μ (wideBasin G S R) ≤ 1/2
  · exact Or.inl hs
  exact Or.inr (by linarith)

omit [Fintype V] in
theorem wide_boundary {A : State G → State G → Prop}
    (ha : ∀ X Y, A X Y → (((X.val \ Y.val).card + (Y.val \ X.val).card : ℕ):ℝ) ≤ R/2)
    {X : State G} (hx : inner A (wideBasin G S R) X) :
    R/2 ≤ ((X.val \ S.val).card:ℝ) ∨
      ((X.val ∩ S.val).card:ℝ) ≤ (S.val.card:ℝ)/4 + R/2 := by
  obtain ⟨_,Y,hy,hn⟩ := hx
  have he := ha X Y hy
  rw [Nat.cast_add] at he
  by_contra! hh
  apply hn
  constructor
  · have hs : Y.val \ S.val ⊆ (X.val \ S.val) ∪ (Y.val \ X.val) := by
      intro i
      simp only [mem_sdiff,mem_union]
      tauto
    have hc : ((Y.val \ S.val).card:ℝ) ≤ (X.val \ S.val).card + ((Y.val \ X.val).card:ℝ) := by
      exact_mod_cast (card_le_card hs).trans (card_union_le _ _)
    linarith only [hc,he,hh.1,Nat.cast_nonneg (α:=ℝ) (X.val \ Y.val).card]
  · have hs : X.val ∩ S.val ⊆ (Y.val ∩ S.val) ∪ (X.val \ Y.val) := by
      intro i
      simp only [mem_inter,mem_union,mem_sdiff]
      tauto
    have hc : ((X.val ∩ S.val).card:ℝ) ≤ (Y.val ∩ S.val).card + ((X.val \ Y.val).card:ℝ) := by
      exact_mod_cast (card_le_card hs).trans (card_union_le _ _)
    linarith only [hc,he,hh.2,Nat.cast_nonneg (α:=ℝ) (Y.val \ X.val).card]
end
end Transition.Relaxed
