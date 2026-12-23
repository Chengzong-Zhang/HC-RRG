import Transition.TableOutside
namespace Transition.Table
noncomputable section
open Classical P8Hardcore Finset Filter MeasureTheory BranchHeap Band
open scoped Topology ENNReal
set_option maxHeartbeats 1200000
variable {V : Type} {d : ℕ} {N : V → Fin d → V} {o : V} {T : SimpleGraph V}
  {ν μ : Measure (Record V)} {C B : ℝ} {y : ℕ → ℝ} {l : ℝ} {D : Set V}

variable {x z w : Record V} {i : V} {L M : List V} {J A S : Finset V}

variable {f : Record V → ℝ} {φ : ℕ ↪ V} [Countable V]

def seen (φ : ℕ ↪ V) (ν : Measure (Record V)) :=
  revealed (invariantLabels ν (Set.range φ)) (listedSpin φ)

omit [Countable V] in
theorem seen_bit (hv : i ∈ Set.range φ) :
    Measurable[seen φ ν] (fun x : Record V => x.1 i []) := by
  obtain ⟨n,rfl⟩ := hv
  have hs : Measurable[seen φ ν] (listedSpin φ) :=
    Measurable.mono (show Measurable[MeasurableSpace.comap (listedSpin φ) inferInstance]
      (listedSpin φ) from fun _ h => ⟨_,h,rfl⟩) le_sup_right le_rfl
  exact (measurable_pi_apply n).comp hs

omit [Countable V] in
theorem seen_mask (hS : (↑S : Set V) ⊆ Set.range φ) (A : Finset V) :
    MeasurableSet[seen φ ν] {x : Record V | S.filter (fun i => x.1 i [] = true) = A} := by
  letI : MeasurableSpace (Record V) := seen φ ν
  let F (y : ↑S → Bool) := S.filter (fun i => if hi : i ∈ S then y ⟨i,hi⟩ = true else False)
  have hm : Measurable[seen φ ν] (fun x : Record V => fun i : ↑S => x.1 i []) :=
    measurable_pi_lambda _ fun i => seen_bit (hS i.property)
  have he (x : Record V) : F (fun i => x.1 i []) = S.filter (fun i => x.1 i [] = true) := by
    ext i
    by_cases hi : i ∈ S <;> simp [F,hi]
  have h := hm ((Set.toFinite {y | F y = A}).measurableSet)
  simpa only [Set.preimage_setOf_eq,he] using h

theorem seen_of_fixed (hr : Reversible N ν l) (hN : TreePorts T N)
    (hS : (↑S : Set V) ⊆ Set.range φ) (hf : Measurable f)
    (h : ∀ i ∈ Set.range φ, i ∉ S → ∀ᵐ x ∂ν, f (shift i x) = f x) :
    AEStronglyMeasurable[seen φ ν] f ν := by
  let D := Set.range φ
  obtain ⟨J,hj⟩ := buffer_exists N hS
  have hm : ∀ᵐ x ∂ν, Perfect N x := finite_toggles hr.db hr.positive hr.consistent hr.consistent
  have h₀ : ∀ᵐ x ∂ν, OutsideFixed D S f x := by
    apply ae_all_iff.mpr
    intro i
    by_cases hi : i ∈ D ∧ i ∉ S
    · exact (h i hi.1 hi.2).mono fun _ he _ _ => he
    exact Eventually.of_forall fun _ he he' => (hi ⟨he,he'⟩).elim
  have h₁ : ∀ᵐ x ∂ν, AllFixed D S f x := finite_toggles hr.db hr.positive hr.consistent h₀
  let F := fun x : Record V => S.filter (fun i => x.1 i [] = true)
  let g := fun x => ∑ A ∈ S.powerset, if F x = A then f (put J A x) else 0
  have hg : Measurable[seen φ ν] g := by
    refine Finset.measurable_sum _ fun A hA => Measurable.ite (seen_mask hS A) ?_ measurable_const
    have h₂ : Measurable[(invariantLabels ν D).sets] (fun x => f (put J A x)) := by
      apply invariant_measurable (hf.comp (put_measurable J A))
      intro i hi
      filter_upwards [hm,h₁] with x hx hx'
      exact hx'.put hx hj (mem_powerset.mp hA) hi
    exact h₂.mono le_sup_left le_rfl
  refine ⟨g,hg.stronglyMeasurable,?_⟩
  filter_upwards [hm,h₁] with x hx hx'
  unfold g
  rw [sum_ite_eq,if_pos (show F x ∈ S.powerset from mem_powerset.mpr (filter_subset _ _))]
  exact hx'.agree hx hj.2.1 (Moves.refl _ _)
    (put_moves ((filter_subset _ _).trans hj.1) x) (fun i hi =>
      (hx.put_own hN hj.1 (A:=F x) (fun _ => mem_filter) i hi).symm)

end
end Transition.Table

#print axioms Transition.Table.seen_of_fixed
