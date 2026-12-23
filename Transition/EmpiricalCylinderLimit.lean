import Transition.EmpiricalProjective
import Mathlib.MeasureTheory.Measure.Dirac
import Mathlib.Topology.Sequences
import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability

namespace Transition.Empirical
open Classical Filter Finset MeasureTheory Set
open scoped Topology ENNReal
noncomputable section

variable {V : Type} [Countable V]

private abbrev SpinOn (S : Finset V) := ↑S → Bool

private theorem measurable_read (S : Finset V) :
    Measurable (S.restrict (π := fun _ => Bool)) :=
  measurable_pi_lambda _ (fun v => measurable_pi_apply v.val)

private def cylinderMass (μ : Measure (V → Bool)) (S : Finset V) (x : SpinOn S) : ℝ≥0∞ :=
  μ (S.restrict ⁻¹' {x})

private theorem cylinderMass_projective (μ : Measure (V → Bool)) {I J : Finset V}
    (hJI : J ⊆ I) (x : SpinOn J) :
    cylinderMass μ J x = ∑ y ∈ univ.filter (fun y : SpinOn I => Finset.restrict₂ (π := fun _ => Bool) hJI y = x),
      cylinderMass μ I y := by
  let F := univ.filter (fun y : SpinOn I => Finset.restrict₂ (π := fun _ => Bool) hJI y = x)
  have he : I.restrict (π := fun _ => Bool) ⁻¹' (↑F : Set (SpinOn I)) =
      J.restrict (π := fun _ => Bool) ⁻¹' {x} := by
    ext s
    simp only [F,Set.mem_preimage,mem_coe,mem_filter,Finset.mem_univ,true_and,Set.mem_singleton_iff]
    rfl
  rw [cylinderMass,← he,← sum_measure_preimage_singleton F
    (fun y _ => measurable_read I (measurableSet_singleton y))]
  rfl

/-- A diagonal subsequence converges on every finite cylinder to the
corresponding probabilities of one countably additive spin law. -/
theorem spin_cylinder_subsequence (μ : ℕ → Measure (V → Bool))
    (hμ : ∀ i, IsProbabilityMeasure (μ i)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ ν : Measure (V → Bool), IsProbabilityMeasure ν ∧
      ∀ (S : Finset V) (x : SpinOn S),
        Tendsto (fun i => ((μ (φ i)) (S.restrict ⁻¹' {x})).toReal) atTop
          (𝓝 (ν (S.restrict ⁻¹' {x})).toReal) := by
  let Z := Σ S : Finset V, SpinOn S
  let p (i : ℕ) (z : Z) := cylinderMass (μ i) z.1 z.2
  let E := {g : Z → ℝ≥0∞ | ∀ z, g z ∈ Set.Iic 1}
  have hc : IsCompact E := isCompact_pi_infinite
    (s := fun _ : Z => Set.Iic (1 : ℝ≥0∞)) fun _ => isClosed_Iic.isCompact
  have hp (i : ℕ) : p i ∈ E := by
    letI := hμ i
    exact fun z => (measure_mono (Set.subset_univ _)).trans_eq measure_univ
  obtain ⟨w,hw,φ,hφ,hlim⟩ := hc.tendsto_subseq hp
  let a (S : Finset V) (x : SpinOn S) := w ⟨S,x⟩
  have ha (S : Finset V) (x : SpinOn S) :
      Tendsto (fun i => cylinderMass (μ (φ i)) S x) atTop (𝓝 (a S x)) :=
    (tendsto_pi_nhds.mp hlim) ⟨S,x⟩
  have hs (S : Finset V) : ∑ x, a S x = 1 := by
    have h := tendsto_finset_sum (univ : Finset (SpinOn S)) (fun x _ => ha S x)
    have he (i : ℕ) : (∑ x, cylinderMass (μ (φ i)) S x) = 1 := by
      letI := hμ (φ i)
      unfold cylinderMass
      rw [sum_measure_preimage_singleton univ
        (fun x _ => measurable_read S (measurableSet_singleton x))]
      simp
    exact tendsto_nhds_unique h (tendsto_const_nhds.congr (fun i => (he i).symm))
  let P (S : Finset V) : Measure (SpinOn S) := ∑ x, a S x • Measure.dirac x
  have hP (S : Finset V) (x : SpinOn S) : (P S) {x} = a S x := by
    simp [P,Measure.finset_sum_apply,Measure.dirac_apply,Set.indicator_apply]
  have hproj : IsProjectiveMeasureFamily (α := fun _ : V => Bool) P := by
    intro I J hJI
    apply Measure.ext_of_singleton
    intro x
    have hm : Measurable (Finset.restrict₂ (π := fun _ => Bool) hJI) :=
      measurable_pi_lambda _ (fun v => measurable_pi_apply (⟨v.val,hJI v.property⟩ : I))
    rw [hP,Measure.map_apply hm (measurableSet_singleton x)]
    let F := univ.filter (fun y : SpinOn I => Finset.restrict₂ (π := fun _ => Bool) hJI y = x)
    have he : (↑F : Set (SpinOn I)) = Finset.restrict₂ (π := fun _ => Bool) hJI ⁻¹' {x} := by
      ext y; simp [F]
    rw [← he,← sum_measure_singleton, Finset.sum_congr rfl (fun y _ => hP I y)]
    have ht := tendsto_finset_sum F (fun y _ => ha I y)
    exact tendsto_nhds_unique ((ha J x).congr (fun i => cylinderMass_projective (μ (φ i)) hJI x)) ht
  obtain ⟨ν,hν⟩ := finite_projective_limit hproj
  have hνc (S : Finset V) (x : SpinOn S) : ν (S.restrict ⁻¹' {x}) = a S x := by
    rw [← Measure.map_apply (measurable_read S) (measurableSet_singleton x),hν S,hP]
  have hprob : IsProbabilityMeasure ν := by
    constructor
    have hh := congrArg (fun m : Measure (SpinOn ∅) => m Set.univ) (hν ∅)
    change (ν.map (Finset.restrict (π := fun _ => Bool) ∅)) Set.univ = P ∅ Set.univ at hh
    rw [Measure.map_apply (measurable_read ∅) MeasurableSet.univ,Set.preimage_univ] at hh
    rw [hh,← coe_univ,← sum_measure_singleton]
    simpa only [hP] using hs (∅ : Finset V)
  refine ⟨φ,hφ,ν,hprob, fun S x => ?_⟩
  rw [hνc]
  have hfinite : a S x ≠ ∞ := ne_top_of_le_ne_top ENNReal.one_ne_top (hw (⟨S,x⟩ : Z))
  exact (ENNReal.tendsto_toReal hfinite).comp (ha S x)

end
end Transition.Empirical

#print axioms Transition.Empirical.spin_cylinder_subsequence
