import Transition.SmallActivityBlockCost
import Transition.SmallActivitySub
import Transition.SmallActivityTour
namespace Transition.Local
open P8Hardcore Finset
noncomputable section
open Classical
set_option maxHeartbeats 700000
variable {n d : ℕ} (G : Graph n) {q : ℝ}

def family (i : Fin n) (t : ℕ) := (layer n t).filter fun A => Whole G A ∧ i ∈ A

def charge (q : ℝ) (B : Finset (Fin n)) (i : Fin n) :=
  ∑ t ∈ range (n+1), ∑ A ∈ family G i t, if A ⊆ B then componentCost q t else 0

theorem family_count (hd : DegreeLE G d) (i : Fin n) (t : ℕ) :
    (family G i t).card ≤ d^(2*(t-1)) := by
  refine (card_le_card ?_).trans (trace_count G hd i (2*(t-1)))
  intro A ha
  obtain ⟨hl,hh,hi⟩ := mem_filter.mp ha
  obtain ⟨p,hp,he⟩ := whole_tour G hh hi
  have h := trace_walk G p
  rw [hp,he,(mem_powersetCard.mp hl).2] at h
  exact h

theorem cost_nonneg (hq : 0 < q) (t : ℕ) : 0 ≤ componentCost q t := by
  unfold componentCost
  positivity

theorem charge_nonneg (hq : 0 < q) (B : Finset (Fin n)) (i : Fin n) :
    0 ≤ charge G q B i := by
  apply sum_nonneg
  intro t _
  apply sum_nonneg
  intro A _
  split
  · exact cost_nonneg hq _
  · rfl

theorem charge_mono (hq : 0 < q) {A B : Finset (Fin n)} (h : A ⊆ B) (i : Fin n) :
    charge G q A i ≤ charge G q B i := by
  apply sum_le_sum
  intro t _
  apply sum_le_sum
  intro C _
  by_cases hc : C ⊆ A
  · rw [if_pos hc,if_pos (Subset.trans hc h)]
  · rw [if_neg hc]
    split
    · exact cost_nonneg hq _
    · rfl

theorem charge_whole (hq : 0 < q) {B : Finset (Fin n)} (h : Whole G B) {i} (hi : i ∈ B) :
    componentCost q B.card ≤ charge G q B i := by
  have hb : B.card ≤ n := by simpa using card_le_univ B
  have hm : B ∈ family G i B.card :=
    mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _,rfl⟩,h,hi⟩
  have ht : B.card ∈ range (n+1) := mem_range.mpr (by omega)
  have hn (t) (A : Finset (Fin n)) : 0 ≤ if A ⊆ B then componentCost q t else 0 := by
    split
    · exact cost_nonneg hq _
    · rfl
  unfold charge
  refine le_trans ?_ (single_le_sum (fun t _ => sum_nonneg (fun A _ => hn t A)) ht)
  exact (le_of_eq (if_pos (Subset.refl B)).symm).trans
    (single_le_sum (fun A _ => hn B.card A) hm)

theorem loss_charge (u : Fin n → ℝ) (f : State G → ℝ) {a : ℝ}
    (ha : 0 < a) (ha' : a ≤ 1) (hq : 0 < q) (hq' : q ≤ a/(1+1.05))
    (hu : ∀ i, a ≤ u i ∧ u i ≤ 1.05) (B : Finset (Fin n)) :
    blockLoss G (hardCore G u) f B ≤ ∑ i ∈ B, charge G q B i * siteCost G u f i := by
  have hp (i) := ha.trans_le (hu i).1
  induction B using Finset.strongInductionOn
  rename_i B ih
  by_cases h : Whole G B
  · refine (block_cost G u f ha ha' hq hq' hu B).trans ?_
    rw [mul_sum]
    exact sum_le_sum fun i hi => mul_le_mul_of_nonneg_right
      (charge_whole G hq h hi) (siteCost_nonneg G u f hp i)
  unfold Whole at h
  push_neg at h
  obtain ⟨A,C,hs,he,hA,hC,_⟩ := h
  have haB : A ⊂ B := by
    rw [← he]
    refine ⟨subset_union_left,fun h => ?_⟩
    obtain ⟨i,hi⟩ := hC
    exact disjoint_left.mp hs.1 (h (mem_union_right _ hi)) hi
  have hcB : C ⊂ B := by
    rw [← he]
    refine ⟨subset_union_right,fun h => ?_⟩
    obtain ⟨i,hi⟩ := hA
    exact disjoint_left.mp hs.1 hi (h (mem_union_left _ hi))
  have hh (D : Finset (Fin n)) (hD : D ⊂ B) :
      blockLoss G (hardCore G u) f D ≤ ∑ i ∈ D, charge G q B i * siteCost G u f i :=
    (ih D hD).trans (sum_le_sum fun i _ => mul_le_mul_of_nonneg_right
      (charge_mono G hq hD.1 i) (siteCost_nonneg G u f hp i))
  have h' := (loss_subadditive G A C u hs hp f).trans (add_le_add (hh A haB) (hh C hcB))
  rw [← sum_union hs.1,he] at h'
  exact h'
end
end Transition.Local
#print axioms Transition.Local.loss_charge
