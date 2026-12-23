import Transition.TableConditional
namespace Transition.Table
noncomputable section
open Classical P8Hardcore Finset Filter MeasureTheory BranchHeap Band
open scoped Topology ENNReal
set_option maxHeartbeats 1200000
variable {V : Type} {d : ℕ} {N : V → Fin d → V} {o : V} {T : SimpleGraph V}
  {ν μ : Measure (Record V)} {C B : ℝ} {y : ℕ → ℝ} {l : ℝ} {D : Set V}

open scoped InnerProductSpace
variable [Countable V] [IsProbabilityMeasure ν] {f : Record V → ℝ}

variable {φ : ℕ ↪ V}

omit [Countable V] [IsProbabilityMeasure ν] in
theorem seen_le : seen φ ν ≤ (inferInstance : MeasurableSpace (Record V)) :=
  sup_le invariant_sub (show Measurable (listedSpin φ) by unfold listedSpin; fun_prop).comap_le

theorem tail_measurable (hr : Reversible N ν l) (hN : TreePorts T N)
    (hf : MemLp f 2 ν) {p : V → ℝ} (hp : Summable p)
    {c : ℝ} (hc : 0 < c)
    (he : ∀ J : Finset V, (↑J : Set V) ⊆ Set.range φ →
      c*‖hf.toLp _ - conditional hf ↑J‖^2 ≤ ∑ i ∈ J, p i) :
    AEStronglyMeasurable[seen φ ν] f ν := by
  have hclosed : IsClosed {z : Vector ν | AEStronglyMeasurable[seen φ ν] z ν} :=
    isClosed_aestronglyMeasurable seen_le
  suffices h : hf.toLp _ ∈ closure {z : Vector ν | AEStronglyMeasurable[seen φ ν] z ν} by
    rw [hclosed.closure_eq] at h
    exact (show AEStronglyMeasurable[seen φ ν] (hf.toLp _) ν from h).congr hf.coeFn_toLp
  apply Metric.mem_closure_iff.mpr
  intro ε hε
  obtain ⟨R,hR⟩ := summable_iff_vanishing_norm.mp hp (c*(ε/2)^2) (by positivity)
  let S := R.filter (· ∈ Set.range φ)
  let J := fun k => (range k).image φ \ S
  have hJ : Monotone J := fun _ _ h => sdiff_subset_sdiff (image_mono φ (range_mono h)) (Subset.refl _)
  have h' (k) : (↑(J k) : Set V) ⊆ Set.range φ := by
    intro i hi
    obtain ⟨j,_,hj⟩ := mem_image.mp (mem_sdiff.mp hi).1
    exact ⟨j,hj⟩
  have hj (k) : Disjoint (J k) R := disjoint_left.mpr fun i hi hi' =>
    (mem_sdiff.mp hi).2 (mem_filter.mpr ⟨hi',h' k hi⟩)
  obtain ⟨z,hz,hfixed⟩ := conditional_limit hr hf (fun k => ↑(J k))
    (fun i j h => show (↑(J i) : Set V) ⊆ ↑(J j) from fun _ ht => hJ h ht)
  have h₀ : c * ‖hf.toLp _ - z‖^2 ≤ c*(ε/2)^2 := by
    apply le_of_tendsto (((tendsto_const_nhds (x:=hf.toLp _) |>.sub hz).norm.pow 2).const_mul c)
    apply Eventually.of_forall
    intro k
    exact (he (J k) (h' k)).trans ((Real.le_norm_self _).trans (hR _ (hj k)).le)
  refine ⟨z,seen_of_fixed (S:=S) hr hN (fun _ hi => (mem_filter.mp hi).2)
    (Lp.stronglyMeasurable _).measurable ?_,?_⟩
  · rintro i ⟨j,rfl⟩ hi
    exact hfixed _ (Set.mem_iUnion.mpr ⟨j+1,
      mem_sdiff.mpr ⟨mem_image_of_mem _ (mem_range.mpr (Nat.lt_succ_self j)), hi⟩⟩)
  rw [dist_eq_norm]
  exact (le_of_sq_le_sq (le_of_mul_le_mul_left h₀ hc) (by positivity)).trans_lt
    (half_lt_self hε)

end
end Transition.Table

#print axioms Transition.Table.tail_measurable
