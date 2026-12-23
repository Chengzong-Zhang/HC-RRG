import Transition.SmallActivityLocalLSI
namespace Transition.Part
open P8Hardcore Finset SimpleGraph
noncomputable section
open Classical
set_option maxHeartbeats 600000
variable {n : ℕ} {V : Type} [DecidableEq V] (R : V → Finset V)

def grow (A : Finset V) := A ∪ A.biUnion R

def hop (i : V) : ℕ → Finset V
  | 0 => {i}
  | t+1 => grow R (hop i t)

def rim (i : V) (t : ℕ) := hop R i (t+1) \ hop R i t

theorem grow_mono {A B : Finset V} (h : A ⊆ B) : grow R A ⊆ grow R B :=
  union_subset_union h (biUnion_subset_biUnion_of_subset_left R h)

theorem self_hop (i : V) (t : ℕ) : i ∈ hop R i t := by
  induction t with
  | zero => simp [hop]
  | succ t ih => exact mem_union_left _ ih

theorem hop_neighbor {i j : V} (h : i ∈ R j) (t : ℕ) :
    hop R i t ⊆ hop R j (t+1) := by
  induction t with
  | zero => simpa [hop,grow] using (show i = j ∨ i ∈ R j from .inr h)
  | succ t ih => exact grow_mono R ih

theorem rim_parent {i j : V} {t : ℕ} (hj : j ∈ rim R i t) :
    ∃ k ∈ hop R i t, j ∈ R k := by
  obtain ⟨h1,h2⟩ := mem_sdiff.mp hj
  exact mem_biUnion.mp ((mem_union.mp h1).resolve_left h2)

theorem rim_succ {i : V} {t : ℕ} :
    rim R i (t+1) ⊆ (rim R i t).biUnion (fun j => R j \ hop R i t) := by
  intro k hk
  obtain ⟨j,hj,hkj⟩ := rim_parent R hk
  have hn := (mem_sdiff.mp hk).2
  have h0 : j ∉ hop R i t := fun hj' => hn
    (mem_union_right _ (mem_biUnion.mpr ⟨j,hj',hkj⟩))
  exact mem_biUnion.mpr ⟨j,mem_sdiff.mpr ⟨hj,h0⟩,
    mem_sdiff.mpr ⟨hkj,fun h => hn (mem_union_left _ h)⟩⟩

theorem rim_count (hr : ∀ i, (R i).card ≤ 2) (hs : ∀ i j, i ∈ R j → j ∈ R i)
    (i : V) (t : ℕ) : (rim R i t).card ≤ 2 := by
  induction t with
  | zero =>
    refine (card_le_card ?_).trans (hr i)
    intro j hj
    obtain ⟨k,hk,hj⟩ := rim_parent R hj
    simpa only [show k = i from mem_singleton.mp hk] using hj
  | succ t ih =>
    refine ((card_le_card (rim_succ R)).trans card_biUnion_le).trans ?_
    have h (j) (hj : j ∈ rim R i t) : (R j \ hop R i t).card ≤ 1 := by
      obtain ⟨k,hk,hjk⟩ := rim_parent R hj
      have hsub : R j \ hop R i t ⊆ (R j).erase k := by
        intro v hv
        exact mem_erase.mpr ⟨fun e => (mem_sdiff.mp hv).2 (e.symm ▸ hk),(mem_sdiff.mp hv).1⟩
      exact Nat.le_of_lt_succ ((card_le_card hsub).trans_lt
        ((card_erase_lt_of_mem (hs j k hjk)).trans_le (hr j)))
    exact (sum_le_sum h).trans (by simpa using ih)

theorem rim_large {i : V} {t : ℕ} (h : (rim R i t).Nonempty) :
    t+1 ≤ (hop R i t).card := by
  induction t with
  | zero => simp [hop]
  | succ t ih =>
    have hn : (rim R i t).Nonempty := by
      obtain ⟨k,hk⟩ := h
      obtain ⟨j,hj,_⟩ := mem_biUnion.mp (rim_succ R hk)
      exact ⟨j,hj⟩
    obtain ⟨k,hk⟩ := hn
    have hlt : hop R i t ⊂ hop R i (t+1) :=
      ⟨subset_union_left,fun hs => (mem_sdiff.mp hk).2 (hs (mem_sdiff.mp hk).1)⟩
    exact Nat.succ_le_of_lt ((ih ⟨_,hk⟩).trans_lt (card_lt_card hlt))

theorem window_diff (hr : ∀ i, (R i).card ≤ 2) (hs : ∀ i j, i ∈ R j → j ∈ R i)
    {i j : V} (h : i ∈ R j) (k : ℕ) :
    (hop R i k \ hop R j k).card ≤ 2 ∧
    ((hop R i k \ hop R j k).Nonempty → k+1 ≤ (hop R j k).card) := by
  have he : hop R i k \ hop R j k ⊆ rim R j k := by
    intro v hv
    exact mem_sdiff.mpr ⟨hop_neighbor R h k (mem_sdiff.mp hv).1,(mem_sdiff.mp hv).2⟩
  exact ⟨(card_le_card he).trans (rim_count R hr hs j k),fun hn => rim_large R (hn.mono he)⟩

end
end Transition.Part
#print axioms Transition.Part.window_diff
