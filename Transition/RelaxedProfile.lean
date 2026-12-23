import Transition.Insertion
import Transition.RelaxedGraph
namespace Transition.Relaxed
open P8Hardcore Finset
noncomputable section
open Classical
variable {V : Type} [Fintype V] (G : SimpleGraph V) (S : State G) (σ : Bool) (M : SimpleGraph V)

/-- Edge rule for both graphs of §4. -/
def edgeRule := ∀ i j, M.Adj i j ↔ G.Adj i j ∧ (σ = true ∨ i ∈ S.val ∨ j ∈ S.val)

theorem base_rule : edgeRule G S true G := fun i j => by simp
theorem relaxed_rule : edgeRule G S false (graph G S) := fun i j => by simp [graph]

theorem split_state (hr : edgeRule G S σ M) (j : ℕ) (Y : State M)
    (hj : (Y.val \ S.val).card = j) :
    (Y.val \ S.val) ∈ layers G S.val σ j ∧ Y.val ∩ S.val ⊆ freeSites G S.val (Y.val \ S.val) := by
  have hind := (SimpleGraph.isIndepSet_iff M).mp Y.property
  refine ⟨mem_filter.mpr ⟨mem_univ _,hj,disjoint_left.mpr
    (fun _ hy hs => (mem_sdiff.mp hy).2 hs),?_⟩,?_⟩
  · intro h
    refine (SimpleGraph.isIndepSet_iff _).mpr (fun i hi k hk hn ha => ?_)
    exact hind (mem_sdiff.mp hi).1 (mem_sdiff.mp hk).1 hn ((hr _ _).mpr ⟨ha,Or.inl h⟩)
  · intro i hi
    obtain ⟨h1,h2⟩ := mem_inter.mp hi
    exact mem_filter.mpr ⟨h2,fun k hk ha => hind h1 (mem_sdiff.mp hk).1 ha.ne
      ((hr _ _).mpr ⟨ha,Or.inr (Or.inl h2)⟩)⟩

theorem merge_state (hr : edgeRule G S σ M) {j : ℕ} {B T : Finset V}
    (hb : B ∈ layers G S.val σ j) (ht : T ⊆ freeSites G S.val B) :
    M.IsIndepSet (↑(B ∪ T) : Set V) := by
  obtain ⟨_,_,hd,hi⟩ := mem_filter.mp hb
  refine (SimpleGraph.isIndepSet_iff _).mpr ?_
  intro i h1 k h2 hn ha
  obtain ⟨had,hr'⟩ := (hr i k).mp ha
  rcases mem_union.mp h1 with h1|h1 <;> rcases mem_union.mp h2 with h2|h2
  · have hs : σ = true := hr'.resolve_right (fun h => h.elim
      (disjoint_left.mp hd h1) (disjoint_left.mp hd h2))
    exact (SimpleGraph.isIndepSet_iff _).mp (hi hs) h1 h2 hn had
  · exact (mem_filter.mp (ht h2)).2 i h1 had.symm
  · exact (mem_filter.mp (ht h1)).2 k h2 had
  · exact (SimpleGraph.isIndepSet_iff _).mp S.property
      (mem_filter.mp (ht h1)).1 (mem_filter.mp (ht h2)).1 hn had

def layerWeight (j : ℕ) (z : ℝ) :=
  ∑ Y : State M with (Y.val \ S.val).card = j, weight M (fun _ => z) Y

theorem layer_formula (hr : edgeRule G S σ M) (j : ℕ) (z : ℝ) :
    layerWeight G S M j z = z^j * H G S.val σ j z := by
  have hmap (Y : State M) (hy : Y ∈ univ.filter fun X : State M => (X.val \ S.val).card = j) :
      Y.val \ S.val ∈ layers G S.val σ j := (split_state G S σ M hr j Y (mem_filter.mp hy).2).1
  rw [layerWeight,← sum_fiberwise_of_maps_to hmap,H,mul_sum]
  refine sum_congr rfl fun B hb => ?_
  have hprod : (1+z)^(freeSites G S.val B).card =
      ∑ T ∈ (freeSites G S.val B).powerset, ∏ _ ∈ T, z := by
    simpa using (prod_one_add (f:=fun _ => z) (freeSites G S.val B))
  rw [hprod,mul_sum]
  refine sum_bij (fun Y _ => Y.val ∩ S.val) ?_ ?_ ?_ ?_
  · intro Y hy
    obtain ⟨hy',he⟩ := mem_filter.mp hy
    change (Y.val ∩ S.val) ∈ (freeSites G S.val B).powerset
    rw [← he]
    exact mem_powerset.mpr (split_state _ _ _ _ hr j Y (mem_filter.mp hy').2).2
  · intro X hx Y hy he
    change X.val ∩ S.val = Y.val ∩ S.val at he
    apply Subtype.ext
    calc
      _ = X.val \ S.val ∪ (X.val ∩ S.val) := (sdiff_union_inter _ _).symm
      _ = Y.val := by rw [(mem_filter.mp hx).2,he,← (mem_filter.mp hy).2,sdiff_union_inter]
  · intro T ht
    have hs : T ⊆ S.val := fun i hi => (mem_filter.mp (mem_powerset.mp ht hi)).1
    let Y : State M := ⟨B ∪ T,merge_state G S σ M hr hb (mem_powerset.mp ht)⟩
    obtain ⟨_,hcard,hd,_⟩ := mem_filter.mp hb
    have hB : Y.val \ S.val = B := by
      ext i
      simp only [Y,mem_sdiff,mem_union]
      exact ⟨fun h => h.1.resolve_right (fun hi => h.2 (hs hi)),
        fun hi => ⟨Or.inl hi,disjoint_left.mp hd hi⟩⟩
    refine ⟨Y,mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,by rw [hB,hcard]⟩, hB⟩,?_⟩
    ext i
    simp only [Y,mem_inter,mem_union]
    exact ⟨fun h => h.1.resolve_left (fun hi => disjoint_left.mp hd hi h.2),
      fun hi => ⟨Or.inr hi,hs hi⟩⟩
  · intro Y hy
    have hd : Disjoint (Y.val \ S.val) (Y.val ∩ S.val) :=
      disjoint_left.mpr fun _ h h' => (mem_sdiff.mp h).2 (mem_inter.mp h').2
    have he := prod_union (f:=fun _ => z) hd
    have hp : (∏ _ ∈ Y.val \ S.val, z) = z ^ j := by
      rw [prod_const,(mem_filter.mp (mem_filter.mp hy).1).2]
    rw [sdiff_union_inter,hp] at he
    exact he
end
end Transition.Relaxed
