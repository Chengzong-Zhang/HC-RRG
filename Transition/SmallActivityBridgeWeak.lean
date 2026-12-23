import Transition.SmallActivityBridgeSpinApprox
namespace Transition.Band
noncomputable section
open Classical P8Hardcore Finset SimpleGraph Filter MeasureTheory
open scoped Topology
set_option maxHeartbeats 1000000
variable {V : Type} [Countable V] {d : ℕ} {T : SimpleGraph V} {N : V → Fin d → V} {o : V}

theorem close_spin_integral {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (X : Ω → V → Bool) (hX : Measurable X)
    {f : (V → Bool) → ℝ} (hf : Continuous f) (hb : ∀ x, 0 ≤ f x ∧ f x ≤ 1)
    {S : Finset V} {g : (↑S → Bool) → ℝ} (hg : ∀ x, 0 ≤ g x ∧ g x ≤ 1)
    {ε : ℝ} (he : ∀ x, |f x - g (readSpin S x)| ≤ ε) :
    |(∫ w, f (X w) ∂μ) -
      P8Hardcore.mean (fun a => (μ {w | readSpin S (X w) = a}).toReal) g| ≤ ε := by
  have hm : Measurable (fun w => readSpin S (X w)) :=
    measurable_pi_lambda _ fun i => (measurable_pi_apply i.val).comp hX
  rw [finite_integral μ _ (fun a => hm (measurableSet_singleton a))]
  have hi (φ : Ω → ℝ) (hφ : Measurable φ) (hp : ∀ w, 0 ≤ φ w ∧ φ w ≤ 1) :
      Integrable φ μ := by
    apply (integrable_const (μ:=μ) (1:ℝ)).mono' hφ.aestronglyMeasurable
    exact Eventually.of_forall fun w => by simpa [Real.norm_eq_abs,abs_of_nonneg (hp w).1]
      using (hp w).2
  rw [← integral_sub (hi (fun w => f (X w)) (hf.measurable.comp hX) (fun _ => hb _))
    (hi (fun w => g (readSpin S (X w))) ((measurable_of_finite g).comp hm) (fun _ => hg _))]
  have h := norm_integral_le_of_norm_le_const (μ:=μ) (f:=fun w => f (X w) - g (readSpin S (X w)))
    (C:=ε) (Eventually.of_forall fun w => by rw [Real.norm_eq_abs]; exact he _)
  simpa [Real.norm_eq_abs,Measure.real] using h

theorem CoverLimit.weak {n : ℕ → ℕ} {G : ∀ i, Graph (n i)}
    {s : ∀ i, Fin (n i) → Bool} {c : ∀ i, RandomCover N o (G i) (s i)}
    {ν : Measure (V → Bool)} [IsProbabilityMeasure ν]
    (h : CoverLimit N o c ν id) (hN : TreePorts T N) :
    WeakSpinLimit (fun i => (c i).graph hN) ν := by
  intro f hf hb
  refine Metric.tendsto_nhds.mpr fun ε he => ?_
  obtain ⟨S,g,hg,ha⟩ := continuous_spin_approx hf hb (show 0 < ε/3 by positivity)
  let m := fun a => (ν {ω | readSpin S ω = a}).toReal
  have hν := close_spin_integral ν id measurable_id hf hb hg ha
  have ht : Tendsto (fun i => P8Hardcore.mean ((c i).freq S) g) atTop
      (𝓝 (P8Hardcore.mean m g)) := by
    exact tendsto_finset_sum _ fun a _ => ((tendsto_pi_nhds.mp (h.converges S)) a).mul_const (g a)
  filter_upwards [(Metric.tendsto_nhds.mp ht) (ε/3) (by positivity)] with i hi
  letI := (c i).space
  letI := (c i).prob
  have hu := close_spin_integral (c i).law (fun w => s i ∘ (c i).proj w)
    (c i).spin_measurable hf hb hg ha
  change dist (∫ w, f (s i ∘ (c i).proj w) ∂(c i).law) (∫ x, f x ∂ν) < ε
  change |(∫ x, f x ∂ν) - P8Hardcore.mean m g| ≤ ε/3 at hν
  change |(∫ w, f (s i ∘ (c i).proj w) ∂(c i).law) -
    P8Hardcore.mean ((c i).freq S) g| ≤ ε/3 at hu
  rw [Real.dist_eq] at hi ⊢
  rw [abs_lt] at hi ⊢
  rw [abs_le] at hu hν
  constructor <;> linarith only [hi.1,hi.2,hu.1,hu.2,hν.1,hν.2]

end
end Transition.Band
#print axioms Transition.Band.CoverLimit.weak