import Transition.FineRegular

namespace Transition.Fine
noncomputable section
open Real Finset Classical EscapeMarks
variable {n d : ℕ} {S T : Finset (Fin n)} {p : Pairing n d}

def outside (d : ℕ) (x t : ℝ) :=
  x-t ≤ 2*tiny d ∨ exp (-5000) ≤ 2*d*(x-t)

theorem regular_outside (hn : 0 < n) (hS : regular S p) (hT : noInternalPairs T p)
    (he : T.card = S.card) :
    outside d ((S.card:ℝ)/n) ((↑(S ∩ T).card:ℝ)/n) := by
  let B := T \ S
  let D := S \ T
  have hc : (S ∩ T).card ≤ S.card := card_le_card inter_subset_left
  have hD : D.card = S.card - (S ∩ T).card := by
    rw [show D = S \ (S ∩ T) by ext; simp [D],card_sdiff inter_subset_left]
  have hB : B.card = D.card := by
    rw [hD,show B = T \ (S ∩ T) by ext; simp [B],card_sdiff inter_subset_right,he]
  have hN : 0 < (n:ℝ) := by positivity
  unfold outside
  rw [← sub_div,← Nat.cast_sub hc,← hD,← hB,div_le_iff₀ hN,← mul_div_assoc,le_div_iff₀ hN]
  apply Classical.byContradiction
  intro hb
  push_neg at hb
  let Y := B.filter fun v => (hitsB S p v:ℝ) < 0.003*L d
  let Z := B \ Y
  have hY : Y ⊆ B := filter_subset _ _
  have hZ : Z ⊆ B := sdiff_subset
  have hs : B ⊆ univ \ S := fun v hv => mem_sdiff.mpr ⟨mem_univ _,(mem_sdiff.mp hv).2⟩
  have hsplit : (Y.card:ℝ) + Z.card = B.card := by
    exact_mod_cast (show Y.card + Z.card = B.card by rw [add_comm,card_sdiff_add_card_eq_card hY])
  have hin (A : Finset (Fin n)) : A.card ∈ range (n+1) :=
    mem_range.mpr (Nat.lt_succ_of_le (by simpa using card_le_univ A))
  apply hS.2
  rcases le_total Z.card Y.card with h|h
  · refine ⟨0,mem_range.mpr (by omega),Y.card,hin Y,⟨?_,Nat.zero_le _,?_⟩,
      ∅,mem_powersetCard.mpr ⟨empty_subset _,card_empty⟩,Y,
      mem_powersetCard.mpr ⟨subset_univ _,rfl⟩,hS.1,hY.trans hs,?_⟩
    · linarith [show (Z.card:ℝ) ≤ Y.card by exact_mod_cast h]
    · simp only [Nat.cast_zero,mul_zero]
      positivity
    · rw [if_pos rfl]
      exact fun v hv => (mem_filter.mp hv).2
  · have hc' : (Y.card:ℝ) ≤ Z.card := by exact_mod_cast h
    refine ⟨D.card,hin D,Z.card,hin Z,⟨by linarith,?_,?_⟩,D,
      mem_powersetCard.mpr ⟨subset_univ _,rfl⟩,Z,mem_powersetCard.mpr ⟨subset_univ _,rfl⟩,
      hS.1,hZ.trans hs,?_⟩
    · rw [← hB]
      exact_mod_cast (show (B.card:ℝ) ≤ 2*Z.card by linarith)
    · rw [← hB]
      linarith
    · have ht : 0 < tiny d := exp_pos _
      have hp : 0 < (B.card:ℝ) := lt_trans (by positivity) hb.1
      rw [if_neg (hB ▸ (Nat.cast_pos.mp hp).ne' : D.card ≠ 0)]
      intro v hv
      have hv' := (mem_sdiff.mp hv).1
      have ha : ¬ (hitsB S p v:ℝ) < 0.003*L d :=
        fun ha => (mem_sdiff.mp hv).2 (mem_filter.mpr ⟨hv',ha⟩)
      have eq : hitsB (S \ (S \ D)) p v = hitsB S p v := by
        unfold hitsB
        congr 1
        ext j
        have hnt := hT (v,j) (mem_sdiff.mp hv').1
        simp [mem_sdiff,D,show (p.val (v,j)).1 ∉ T from hnt]
      rw [eq]
      exact le_of_not_gt ha

end
end Transition.Fine
