import Transition.SmallActivityPinnedLaw
namespace Transition.Local
open P8Hardcore Finset SimpleGraph
noncomputable section
open Classical
set_option maxHeartbeats 750000
variable {n : ℕ} (G : Graph n) (B : Finset (Fin n)) (X : State G)

def joinExterior (Y : State G) : State G :=
  if h : G.IsIndepSet (↑((fixedPart G B X).val ∪ Y.val)) then
    ⟨_,h⟩ else emptyState G

def restore (Y : State (Residual G B X)) :=
  joinExterior G B X (unpin G B X Y)

theorem join_free {Y : State G} (hy : Y ∈ extFiber G B X) :
    joinExterior G B X (freePart G B Y) = Y := by
  have h := fixed_union G B X hy
  have hh : G.IsIndepSet (↑((fixedPart G B X).val ∪ (freePart G B Y).val)) := by
    rw [h]; exact Y.property
  rw [joinExterior,dif_pos hh]
  exact Subtype.ext h

theorem restored (Z : State (Residual G B X)) :
    restore G B X Z ∈ extFiber G B X ∧ freePart G B (restore G B X Z) = unpin G B X Z := by
  obtain ⟨Y,hy,e⟩ := free_joint G B X (unpin G B X Z)
    (fun _ h => property_of_mem_map_subtype Z.val h)
  rw [restore,← e,join_free G B X hy]
  exact ⟨hy,rfl⟩

theorem restore_mem (Z : State (Residual G B X)) (i : ↥(freeSet G B X)) :
    i.val ∈ (restore G B X Z).val ↔ i ∈ Z.val := by
  have hi := (mem_filter.mp i.property).1
  have he := (restored G B X Z).2
  have hh : i.val ∈ (freePart G B (restore G B X Z)).val ↔ i ∈ Z.val := by
    rw [he]
    change i.val ∈ Z.val.map (Function.Embedding.subtype _) ↔ _
    exact mem_map' (Function.Embedding.subtype (fun i => i ∈ freeSet G B X)) (a:=i)
  simpa only [freePart,mem_inter,hi,and_true] using hh

theorem restore_fixed (Z : State (Residual G B X)) {i} (hi : i ∉ B) :
    i ∈ (restore G B X Z).val ↔ i ∈ X.val := by
  have he := (mem_filter.mp (restored G B X Z).1).2
  simpa [hi] using (show i ∈ (restore G B X Z).val \ B ↔ i ∈ X.val \ B by rw [he])

theorem restore_forced (Z : State (Residual G B X)) {i} (hi : i ∈ B)
    (h : i ∉ freeSet G B X) : i ∉ (restore G B X Z).val :=
  fun hh => h (free_subset G B X (restored G B X Z).1 (mem_inter.mpr ⟨hh,hi⟩))

theorem restore_erase (Z : State (Residual G B X)) (i : ↥(freeSet G B X)) :
    restore G B X (eraseState (Residual G B X) Z i) =
      eraseState G (restore G B X Z) i.val := by
  apply Subtype.ext
  ext k
  rw [erase_val,mem_erase]
  by_cases hk : k ∈ freeSet G B X
  · let j : ↥(freeSet G B X) := ⟨k,hk⟩
    rw [show k = j.val from rfl,restore_mem,restore_mem]
    have he : j ∈ (eraseState (Residual G B X) Z i).val ↔ j ≠ i ∧ j ∈ Z.val :=
      @Finset.mem_erase _ (fun x y => Classical.propDecidable (x=y)) _ _ _
    rw [he,Subtype.val_injective.ne_iff]
  have hki : k ≠ i.val := fun h => hk (h.symm ▸ i.property)
  rw [and_iff_right hki]
  by_cases hb : k ∈ B
  · exact iff_of_false (restore_forced G B X _ hb hk) (restore_forced G B X _ hb hk)
  · rw [restore_fixed G B X _ hb,restore_fixed G B X _ hb]

theorem restore_mean (u : Fin n → ℝ) (hu : ∀ k, 0 < u k) (f : State G → ℝ) :
    mean (fiberK G (hardCore G u) B X) f =
      @mean _ (Small.stateFintype (Residual G B X))
        (hardCore (Residual G B X) (fun i => u i.val)) (f ∘ restore G B X) := by
  refine Eq.trans ?_ (pinned_law G B X u hu (f ∘ joinExterior G B X))
  rw [fiber_mean,fiber_mean]
  have he (Y) (hy : Y ∈ extFiber G B X) :
      hardCore G u Y * f Y = hardCore G u Y * (f ∘ joinExterior G B X) (freePart G B Y) := by
    rw [Function.comp_apply,join_free G B X hy]
  rw [sum_congr rfl he]
end
end Transition.Local
#print axioms Transition.Local.restore_mean
