import Transition.SmallActivityBridgePrune
namespace Transition.TreeLaw
open Classical P8Hardcore Finset SimpleGraph Filter MeasureTheory
open scoped Topology
noncomputable section
set_option maxHeartbeats 1000000
variable {V : Type} {d : ℕ} {T : SimpleGraph V} {l : ℝ}
  {μ ν : Measure (V → Bool)}
variable [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]

theorem event_equal (ht : T.IsTree) (hl : 0 ≤ l) (hμ : TreeMarkovLaw T d μ l)
    (hν : TreeMarkovLaw T d ν l) (o : V) (S : Finset V) (x : V → Bool) :
    μ.real (event S x) = ν.real (event S x) := by
  induction hn : (∑ v ∈ S, depth ht o v) using Nat.strong_induction_on generalizing S x with
  | h n ih =>
    rcases S.eq_empty_or_nonempty with rfl|hne
    · simp [event]
    obtain ⟨u,hu,hmax⟩ := exists_max_image S (depth ht o) hne
    by_cases he : u = o
    · subst u
      have hS : S = {o} := by
        refine eq_singleton_iff_unique_mem.mpr ⟨hu,?_⟩
        intro v hv
        by_contra h
        obtain ⟨w,_,hw,_⟩ := leaf_side ht o v h
        have hh := hmax v hv
        have h0 : depth ht o o = 0 := depth_eq ht (Walk.IsPath.nil : (Walk.nil : T.Walk o o).IsPath)
        omega
      rw [hS]
      exact singleton_equal hl hμ hν _ _
    exact remove_leaf ht hl hμ hν o u he S hu hmax
      (fun A h y => ih _ (h.trans_eq hn) A y rfl) x

theorem cylinder_equal (ht : T.IsTree) (hl : 0 ≤ l) (hμ : TreeMarkovLaw T d μ l)
    (hν : TreeMarkovLaw T d ν l) (S : Finset V) (x : ↑S → Bool) :
    μ.real {ω | Band.readSpin S ω = x} = ν.real {ω | Band.readSpin S ω = x} := by
  let y : V → Bool := fun v => if h : v ∈ S then x ⟨v,h⟩ else false
  have hy : Band.readSpin S y = x := by funext j;simp [Band.readSpin,y,j.property]
  have h := event_equal ht hl hμ hν (Classical.choice ht.1.nonempty) S y
  rwa [event_read,hy] at h

theorem unique (ht : T.IsTree) (hl : 0 ≤ l) (hμ : TreeMarkovLaw T d μ l)
    (hν : TreeMarkovLaw T d ν l) : μ = ν := by
  have he (E : Set (V → Bool)) (hE : E ∈ measurableCylinders (fun _ : V => Bool)) :
      μ E = ν E := by
    obtain ⟨S,A,_,rfl⟩ := (mem_measurableCylinders _).mp hE
    have hm : Measurable (Band.readSpin S) :=
      measurable_pi_lambda _ (fun i => measurable_pi_apply i.val)
    have hh : μ.map (Band.readSpin S) = ν.map (Band.readSpin S) := by
      apply Measure.ext_of_singleton
      intro x
      rw [Measure.map_apply hm (measurableSet_singleton x),
        Measure.map_apply hm (measurableSet_singleton x)]
      exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp
        (cylinder_equal ht hl hμ hν S x)
    have hA : MeasurableSet A := Set.toFinite A |>.measurableSet
    exact (Measure.map_apply hm hA).symm.trans ((congrArg (fun m : Measure (↑S → Bool) => m A)
      hh).trans (Measure.map_apply hm hA))
  exact ext_of_generate_finite _ generateFrom_measurableCylinders.symm
    isPiSystem_measurableCylinders he (he _ (univ_mem_measurableCylinders _))

end
end Transition.TreeLaw
#print axioms Transition.TreeLaw.unique