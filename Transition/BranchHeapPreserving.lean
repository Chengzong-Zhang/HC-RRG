import Transition.SmallActivityBridgeUnique
namespace Transition.BranchHeap
open Classical MeasureTheory SimpleGraph Function Finset
noncomputable section
set_option maxHeartbeats 1000000
variable {V : Type} {d : ℕ} {T : SimpleGraph V} {l : ℝ} {σ : Measure (V → Bool)}

theorem along_iso (e : T ≃g T) {w u z : V} (h : T.Adj w u)
    (hn : ∀ p : T.Walk u z, ¬(Walk.cons h p).IsPath) :
    ∀ p : T.Walk (e.symm u) (e.symm z),
      ¬(Walk.cons (e.symm.map_adj_iff.mpr h) p).IsPath := by
  intro p hp
  have hmap := Walk.map_isPath_of_injective (f:=e.toHom) e.injective hp
  have hall (x y t : V) (hx : x = w) (hy : y = u) (ht : t = z) :
      ∀ h' : T.Adj x y, ∀ p' : T.Walk y t, ¬(Walk.cons h' p').IsPath := by
    subst x y t
    exact fun _ => hn
  exact hall _ _ _ (RelIso.apply_symm_apply e w) (RelIso.apply_symm_apply e u)
    (RelIso.apply_symm_apply e z) _ (p.map e.toHom) hmap

theorem pull_meas (e : T ≃g T) : Measurable (fun x : V → Bool => x ∘ e.symm) :=
  measurable_pi_lambda _ fun i => measurable_pi_apply (e.symm i)

theorem markov_map (hm : TreeMarkovLaw T d σ l) (e : T ≃g T) :
    TreeMarkovLaw T d (σ.map fun x : V → Bool => x ∘ e.symm) l := by
  obtain ⟨q,hq,hq',he,hm⟩ := hm
  refine ⟨q,hq,hq',he,fun w => ⟨?_,?_⟩⟩
  · have hs : MeasurableSet {x : V → Bool | x w = true} :=
      measurable_pi_apply w (measurableSet_singleton _)
    rw [Measure.map_apply (pull_meas e) hs]
    exact (hm (e.symm w)).1
  intro u h S hw hs y c
  let R := S.image e.symm
  have hw' : e.symm w ∈ R := mem_image_of_mem _ hw
  have hR : ∀ z ∈ R, ∀ p : T.Walk (e.symm u) z,
      ¬(Walk.cons (e.symm.map_adj_iff.mpr h) p).IsPath := by
    intro z hz
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hz
    exact along_iso e h (hs j hj)
  have hback (i : ↑R) : e i ∈ S := by
    obtain ⟨z,hz,he⟩ := mem_image.mp i.property
    rw [← he]
    simpa only [SimpleGraph.Iso.symm,RelIso.apply_symm_apply] using hz
  let y' : ↑R → Bool := fun i => y ⟨e i,hback i⟩
  have hy (i : ↑S) : y' ⟨e.symm i,mem_image_of_mem _ i.property⟩ = y i := by
    apply congrArg y
    exact Subtype.ext (RelIso.apply_symm_apply e i)
  have hsub (x : V → Bool) :
      (∀ i : ↑S, (x ∘ e.symm) i = y i) ↔ ∀ j : ↑R, x j = y' j := by
    constructor
    · intro ha j
      exact (congrArg x (RelIso.symm_apply_apply e j)).symm.trans (ha ⟨e j,hback j⟩)
    · exact fun ha i => (ha ⟨e.symm i,mem_image_of_mem _ i.property⟩).trans (hy i)
  have hA : MeasurableSet {x : V → Bool | ∀ i : ↑S, x i = y i} := by
    simp only [Set.setOf_forall]
    exact MeasurableSet.iInter fun i => measurable_pi_apply i.val (measurableSet_singleton _)
  have hB : MeasurableSet {x : V → Bool | x u = c} :=
    measurable_pi_apply u (measurableSet_singleton _)
  have hAB : MeasurableSet {x : V → Bool | (∀ i : ↑S, x i = y i) ∧ x u = c} := hA.inter hB
  rw [Measure.map_apply (pull_meas e) hAB,Measure.map_apply (pull_meas e) hA]
  have ht := (hm (e.symm w)).2 _ (e.symm.map_adj_iff.mpr h) R hw' hR y' c
  have hw'' : y' ⟨e.symm w,hw'⟩ = y ⟨w,hw⟩ := hy ⟨w,hw⟩
  dsimp only at ht ⊢
  rw [hw''] at ht
  simp only [Set.preimage_setOf_eq,hsub]
  exact ht

theorem markov_preserving [IsProbabilityMeasure σ] (hT : T.IsTree)
    (hm : TreeMarkovLaw T d σ l) (hl : 0 < l) (e : T ≃g T) :
    MeasurePreserving (fun x : V → Bool => x ∘ e.symm) σ σ := by
  haveI : IsProbabilityMeasure (σ.map fun x : V → Bool => x ∘ e.symm) :=
    isProbabilityMeasure_map (pull_meas e).aemeasurable
  exact ⟨pull_meas e,TreeLaw.unique hT hl.le (markov_map hm e) hm⟩

end
end Transition.BranchHeap
#print axioms Transition.BranchHeap.markov_preserving
