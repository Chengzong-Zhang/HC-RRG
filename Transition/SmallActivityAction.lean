import Transition.SmallActivityPinEstimate
namespace Transition.Local
open P8Hardcore Finset SimpleGraph
noncomputable section
open Classical
set_option maxHeartbeats 700000
variable {n : ℕ} (G : Graph n) (B : Finset (Fin n)) (X : State G)

theorem restore_union (Z : State (Residual G B X)) :
    (fixedPart G B X).val ∪ (unpin G B X Z).val = (restore G B X Z).val := by
  rw [← (restored G B X Z).2]
  exact fixed_union G B X (restored G B X Z).1

theorem restore_free (Z : State (Residual G B X)) {i : Fin n} (hi : i ∈ B)
    (ha : Available G (restore G B X Z) i) : i ∈ freeSet G B X := by
  refine mem_filter.mpr ⟨hi,(available_iff_neighbors G _ _).mpr
    ⟨by simp [fixedPart,hi],?_⟩⟩
  intro j hj
  exact ((available_iff_neighbors G _ _).mp ha).2 _ (by rw [← restore_union]; exact mem_union_left _ hj)

theorem restore_available (Z : State (Residual G B X)) (i : ↥(freeSet G B X)) :
    Available G (restore G B X Z) i.val ↔ Available (Residual G B X) Z i := by
  rw [available_iff_neighbors,available_iff_neighbors]
  constructor
  · intro h
    exact ⟨fun hi => h.1 ((restore_mem G B X Z i).mpr hi),fun j hj =>
      h.2 _ ((restore_mem G B X Z j).mpr hj)⟩
  · intro h
    refine ⟨fun hi => h.1 ((restore_mem G B X Z i).mp hi),?_⟩
    intro k hk
    rw [← restore_union] at hk
    rcases mem_union.mp hk with h1|h2
    · exact ((available_iff_neighbors G _ _).mp (mem_filter.mp i.property).2).2 _ h1
    · obtain ⟨j,hj,rfl⟩ := mem_map.mp h2
      exact h.2 j hj

theorem inserted_mem {V : Type} (J : SimpleGraph V) (Z : State J) {i : V}
    (hi : Available J Z i) (j : V) : j ∈ (insertState J Z i hi).val ↔ j = i ∨ j ∈ Z.val :=
  mem_insert

theorem restore_insert (Z : State (Residual G B X)) (i : ↥(freeSet G B X))
    (hi : Available (Residual G B X) Z i) :
    restore G B X (insertState _ Z i hi) =
      insertState G (restore G B X Z) i.val ((restore_available G B X Z i).mpr hi) := by
  apply Subtype.ext
  ext k
  rw [inserted_mem]
  by_cases hk : k ∈ freeSet G B X
  · let j : ↥(freeSet G B X) := ⟨k,hk⟩
    rw [show k = j.val from rfl,restore_mem,restore_mem,inserted_mem,Subtype.val_injective.eq_iff]
  have hki : k ≠ i.val := fun h => hk (h.symm ▸ i.property)
  rw [or_iff_right hki]
  by_cases hb : k ∈ B
  · exact iff_of_false (restore_forced G B X _ hb hk) (restore_forced G B X _ hb hk)
  · rw [restore_fixed G B X _ hb,restore_fixed G B X _ hb]

def pinField (g : Field G) : Field (Residual G B X) := fun i Z => g i.val (restore G B X Z)

theorem legal_pin {g : Field G} (hg : Legal G g) :
    Legal (Residual G B X) (pinField G B X g) :=
  fun i Z h => hg _ _ (mt (restore_available G B X Z i).mp h)

theorem pin_gradient (g : Field G) (Z : State (Residual G B X)) (i j : ↥(freeSet G B X)) :
    birthGradient (Residual G B X) (pinField G B X g i) j Z =
      birthGradient G (g i.val) j.val (restore G B X Z) := by
  by_cases hj : Available (Residual G B X) Z j
  · simp only [birthGradient,dif_pos hj,dif_pos ((restore_available G B X Z j).mpr hj),pinField,restore_insert]
  · simp only [birthGradient,dif_neg hj,dif_neg (mt (restore_available G B X Z j).mp hj)]

theorem pin_polar (u : Fin n → ℝ) (g : Field G) (Z : State (Residual G B X))
    (i j : ↥(freeSet G B X)) :
    polar (Residual G B X) (fun k => u k.val) (pinField G B X g) (pinField G B X g) Z i j =
      polar G u g g (restore G B X Z) i.val j.val := by
  unfold polar
  rw [pin_gradient]
  simp only [pinField,Residual,comap_adj,Subtype.val_injective.eq_iff]
end
end Transition.Local
#print axioms Transition.Local.pin_polar
