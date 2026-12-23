import Transition.SmallActivityHop
import Transition.SmallActivityWin
namespace Transition.Part
open P8Hardcore Finset
noncomputable section
open Classical
set_option maxHeartbeats 800000
variable {n : ℕ}

theorem half_diff {V : Type} [DecidableEq V] (R : V → Finset V)
    (hr : ∀ i, (R i).card ≤ 2) (hs : ∀ i j, i ∈ R j → j ∈ R i)
    {i j : V} (h : i ∈ R j) (k : ℕ) :
    (hop R i k \ hop R j k).card ≤ 1 := by
  induction k with
  | zero => exact (card_le_card sdiff_subset).trans (by simp [hop])
  | succ k ih =>
    have hsub : hop R i (k+1) \ hop R j (k+1) ⊆
        (hop R i k \ hop R j k).biUnion (fun v => R v \ hop R j (k+1)) := by
      intro x hx
      obtain ⟨ha,hb⟩ := mem_sdiff.mp hx
      obtain ⟨v,hv,hxv⟩ := mem_biUnion.mp ((mem_union.mp ha).resolve_left
        (fun h' => hb (hop_neighbor R h k h')))
      exact mem_biUnion.mpr ⟨v,mem_sdiff.mpr ⟨hv,fun hv' => hb
        (mem_union_right _ (mem_biUnion.mpr ⟨v,hv',hxv⟩))⟩,mem_sdiff.mpr ⟨hxv,hb⟩⟩
    refine ((card_le_card hsub).trans card_biUnion_le).trans ?_
    have hh (v) (hv : v ∈ hop R i k \ hop R j k) : (R v \ hop R j (k+1)).card ≤ 1 := by
      obtain ⟨w,hw,hvw⟩ := rim_parent R (i:=j) (t:=k) (j:=v)
        (mem_sdiff.mpr ⟨hop_neighbor R h k (mem_sdiff.mp hv).1,(mem_sdiff.mp hv).2⟩)
      have hle : R v \ hop R j (k+1) ⊆ (R v).erase w := by
        intro x hx
        exact mem_erase.mpr ⟨fun e => (mem_sdiff.mp hx).2
          (mem_union_left _ (e.symm ▸ hw)),(mem_sdiff.mp hx).1⟩
      exact Nat.le_of_lt_succ ((card_le_card hle).trans_lt
        ((card_erase_lt_of_mem (hs v w hvw)).trans_le (hr v)))
    exact (sum_le_sum hh).trans (by simpa using ih)

theorem split_bound (R : Fin n → Finset (Fin n))
    (hr : ∀ i, (R i).card ≤ 2) (hs : ∀ i j, i ∈ R j → j ∈ R i)
    {i j : Fin n} (h : i ∈ R j) (k : ℕ) :
    (∑ π : Rank n, if first π i (hop R i k) ≠ first π j (hop R j k) then (1:ℝ) else 0)
      ≤ 2 / ((k:ℝ)+1) * Fintype.card (Rank n) := by
  let A := hop R i k
  let B := hop R j k
  let U := A ∪ B
  let D := (A \ B) ∪ (B \ A)
  have hsub : D ⊆ U := union_subset_union sdiff_subset sdiff_subset
  have hD : D.card ≤ 2 := (card_union_le _ _).trans
    (Nat.add_le_add (half_diff R hr hs h k) (half_diff R hr hs (hs i j h) k))
  have hU : U.Nonempty := ⟨i,mem_union_left _ (self_hop R i k)⟩
  have hb (π : Rank n) (hn : first π i A ≠ first π j B) : first π i U ∈ D := by
    by_contra hno
    have hm := (first_min π i hU).1
    have hboth : first π i U ∈ A ∧ first π i U ∈ B := by
      simp only [U,D,mem_union,mem_sdiff] at hm hno ⊢
      tauto
    exact hn ((first_restrict π i i hU subset_union_left hboth.1).trans
      (first_restrict π i j hU subset_union_right hboth.2).symm)
  refine (sum_le_sum (s := univ) (g := fun π => if first π i U ∈ D then (1:ℝ) else 0)
      (fun π _ => ?_)).trans ?_
  · change (if first π i A ≠ first π j B then (1:ℝ) else 0) ≤ if first π i U ∈ D then 1 else 0
    by_cases hne : first π i A ≠ first π j B
    · rw [if_pos hne,if_pos (hb π hne)]
    rw [if_neg hne]
    split <;> norm_num
  by_cases hd : D.Nonempty
  · have hu : k+1 ≤ U.card := by
      obtain ⟨x,hx⟩ := hd
      rcases mem_union.mp hx with hx|hx
      · exact ((window_diff R hr hs h k).2 ⟨x,hx⟩).trans (card_le_card subset_union_right)
      · exact ((window_diff R hr hs (hs i j h) k).2 ⟨x,hx⟩).trans (card_le_card subset_union_left)
    rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity),mul_comm]
    refine (mul_le_mul_of_nonneg_right (show (k:ℝ)+1 ≤ U.card by exact_mod_cast hu)
      (sum_nonneg fun _ _ => by split <;> norm_num)).trans ?_
    rw [win_subset i hsub]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hD) (Nat.cast_nonneg _)
  rw [not_nonempty_iff_eq_empty.mp hd]
  simp only [not_mem_empty,if_false,sum_const_zero]
  positivity
end
end Transition.Part
#print axioms Transition.Part.split_bound
