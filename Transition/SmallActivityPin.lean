import Transition.SmallActivityFiberSI
import Transition.SmallActivityMarginal
namespace Transition.Local
open P8Hardcore Finset SimpleGraph
noncomputable section
open Classical
set_option maxHeartbeats 700000
variable {n : ℕ} (G : Graph n) (B : Finset (Fin n)) (X : State G)

def fixedPart : State G :=
  ⟨X.val \ B, X.property.mono (fun _ h => (mem_sdiff.mp h).1)⟩

def freePart : State G :=
  ⟨X.val ∩ B, X.property.mono (fun _ h => (mem_inter.mp h).1)⟩

def freeSet := B.filter (Available G (fixedPart G B X))

def restricted (u : Fin n → ℝ) (i : Fin n) := if i ∈ freeSet G B X then u i else 0

theorem free_subset {Y : State G} (hY : Y ∈ extFiber G B X) :
    (freePart G B Y).val ⊆ freeSet G B X := by
  intro i hi
  obtain ⟨hy,hb⟩ := mem_inter.mp hi
  refine mem_filter.mpr ⟨hb,(available_iff_neighbors _ _ _).mpr ⟨by simp [fixedPart,hb],?_⟩⟩
  intro k hk hadj
  change k ∈ X.val \ B at hk
  rw [← (mem_filter.mp hY).2] at hk
  exact (isIndepSet_iff _).mp Y.property hy (mem_sdiff.mp hk).1 hadj.ne hadj

theorem fixed_union {Y : State G} (hY : Y ∈ extFiber G B X) :
    (fixedPart G B X).val ∪ (freePart G B Y).val = Y.val := by
  change X.val \ B ∪ Y.val ∩ B = Y.val
  rw [← (mem_filter.mp hY).2]
  ext k
  simp only [mem_union,mem_sdiff,mem_inter]
  tauto

theorem free_joint (Y : State G) (hY : Y.val ⊆ freeSet G B X) :
    ∃ Z ∈ extFiber G B X, freePart G B Z = Y := by
  let F := fixedPart G B X
  have hs (i) (hi : i ∈ Y.val) := mem_filter.mp (hY hi)
  have h : G.IsIndepSet (↑(F.val ∪ Y.val) : Set (Fin n)) := by
    apply (isIndepSet_iff _).mpr
    intro i hi j hj hij hadj
    rcases mem_union.mp hi with hi|hi <;> rcases mem_union.mp hj with hj|hj
    · exact (isIndepSet_iff _).mp F.property hi hj hij hadj
    · exact ((available_iff_neighbors G F j).mp (hs j hj).2).2 _ hi hadj.symm
    · exact ((available_iff_neighbors G F i).mp (hs i hi).2).2 _ hj hadj
    · exact (isIndepSet_iff _).mp Y.property hi hj hij hadj
  refine ⟨⟨_,h⟩, mem_filter.mpr ⟨mem_univ _,?_⟩,Subtype.ext ?_⟩
  · change (X.val \ B ∪ Y.val) \ B = X.val \ B
    ext i
    by_cases hi : i ∈ Y.val
    · simp [(hs i hi).1]
    · simp [hi]
  · change (X.val \ B ∪ Y.val) ∩ B = Y.val
    ext i
    by_cases hi : i ∈ Y.val
    · simp [hi,(hs i hi).1]
    · simp [hi]

theorem weight_restricted (u : Fin n → ℝ) {Y : State G} (hY : Y ∈ extFiber G B X) :
    weight G u Y = weight G u (fixedPart G B X) *
      weight G (restricted G B X u) (freePart G B Y) := by
  have hd : Disjoint (fixedPart G B X).val (freePart G B Y).val := by
    rw [disjoint_left]
    exact fun _ h h' => (mem_sdiff.mp h).2 (mem_inter.mp h').2
  unfold weight
  conv_lhs => rw [← fixed_union G B X hY,prod_union hd]
  congr 1
  exact prod_congr rfl fun k hk => (if_pos (free_subset G B X hY hk)).symm

theorem sum_restricted (u : Fin n → ℝ) (f : State G → ℝ) :
    (∑ Y ∈ extFiber G B X, weight G u Y * f (freePart G B Y)) =
      weight G u (fixedPart G B X) * (∑ Y, weight G (restricted G B X u) Y * f Y) := by
  have hr : (∑ Y, weight G (restricted G B X u) Y * f Y) =
      ∑ Y ∈ univ.filter (fun Y : State G => Y.val ⊆ freeSet G B X),
        weight G (restricted G B X u) Y * f Y := by
    rw [sum_filter]
    refine sum_congr rfl fun Y _ => ?_
    by_cases hY : Y.val ⊆ freeSet G B X
    · exact (if_pos hY).symm
    · have hz := weight_out G (restricted G B X u) (S:=freeSet G B X)
        (fun k hk => if_neg hk) Y hY
      rw [if_neg hY,hz,zero_mul]
  rw [hr,mul_sum]
  apply sum_bij (fun Y _ => freePart G B Y)
  · intro Y hY
    exact mem_filter.mpr ⟨mem_univ _,free_subset G B X hY⟩
  · intro Y hY Z hZ e
    apply Subtype.ext
    rw [← fixed_union G B X hY,← fixed_union G B X hZ,e]
  · intro Y hY
    obtain ⟨Z,hZ,e⟩ := free_joint G B X Y (mem_filter.mp hY).2
    exact ⟨Z,hZ,e⟩
  · intro Y hY
    rw [weight_restricted G B X u hY,mul_assoc]

end
end Transition.Local
#print axioms Transition.Local.sum_restricted
