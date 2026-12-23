import Transition.RateTemplate

namespace Transition.Band
noncomputable section
open Real Finset Classical Filter MeasureTheory P8Hardcore
open scoped Topology
variable {V : Type} {d : ℕ} {N : V → Fin d → V} {S : Finset V}
  {z : ℕ → ℝ} {l : ℝ} {ν : Measure (V → Bool)} [IsProbabilityMeasure ν]

theorem delta_integral {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (a : Ω → V → Bool)
    (ha : ∀ (T : Finset V) (y : ↑T → Bool), MeasurableSet {w | readSpin T (a w) = y})
    (N : V → Fin d → V) (l : ℝ) (i : V) (x : ↑S → Bool) :
    mean (fun y => (μ {w | readSpin (scope N i S) (a w) = y}).toReal) (delta N l i x) =
      ∫ w, atom x (a w) - resample N l i (atom x) (a w) ∂μ := by
  rw [finite_integral μ (fun w => readSpin (scope N i S) (a w)) (ha _)]
  simp_rw [delta_read]

theorem CylinderSite.of_frequencies
    (P : ∀ k : ℕ, ∀ S : Finset V, (↑S → Bool) → ℝ)
    (ha : ∀ S, Tendsto (fun k => P k S) atTop
      (𝓝 (fun x => (ν {s | readSpin S s = x}).toReal)))
    (hz : Tendsto z atTop (𝓝 l)) (hl : 0 ≤ l)
    (hres : ∀ (i : V) (S : Finset V) (x : ↑S → Bool),
      Tendsto (fun k => mean (P k (scope N i S)) (delta N (z k) i x)) atTop (𝓝 0)) :
    CylinderSite N ν l := by
  intro i S F _
  have hh := delta_mean (N:=N) i S (fun k => P k (scope N i S)) _
    (ha _) hz hl (hres i S) F
  rw [finite_integral ν _ (read_measurable _),finite_integral ν _ (read_measurable _)] at hh
  simpa only [scope_read,scope_after] using hh

theorem CylinderSite.of_spin_residual
    {μ : ℕ → Measure (V → Bool)} (hμ : ∀ k, IsProbabilityMeasure (μ k))
    (ha : ∀ (S : Finset V) (x : ↑S → Bool), Tendsto
      (fun k => ((μ k) (S.restrict ⁻¹' {x})).toReal) atTop
      (𝓝 (ν (S.restrict ⁻¹' {x})).toReal))
    (hz : Tendsto z atTop (𝓝 l)) (hl : 0 ≤ l)
    (hres : ∀ (i : V) (S : Finset V) (x : ↑S → Bool),
      Tendsto (fun k => ∫ s, atom x s - resample N (z k) i (atom x) s ∂μ k)
        atTop (𝓝 0)) : CylinderSite N ν l := by
  refine CylinderSite.of_frequencies (fun k S x => (μ k {s | readSpin S s = x}).toReal)
    (fun S => tendsto_pi_nhds.mpr (ha S)) hz hl ?_
  intro i S x
  apply (hres i S x).congr
  intro k
  letI := hμ k
  exact (delta_integral (μ k) id read_measurable N (z k) i x).symm

variable {v : V} {n : ℕ → ℕ} {G : ∀ k, SimpleGraph (Fin (n k))}
  {s : ∀ k, Fin (n k) → Bool} {c : ∀ k, RandomCover N v (G k) (s k)}

theorem CylinderSite.of_cover_residual (ha : CoverLimit N v c ν id)
    (hz : Tendsto z atTop (𝓝 l)) (hl : 0 ≤ l)
    (hres : ∀ (i : V) (S : Finset V) (x : ↑S → Bool), Tendsto
      (fun k => ∫ w, atom x (s k ∘ (c k).proj w) -
        resample N (z k) i (atom x) (s k ∘ (c k).proj w) ∂(c k).law)
      atTop (𝓝 0)) : CylinderSite N ν l := by
  refine CylinderSite.of_frequencies (fun k => (c k).freq) ha.converges hz hl ?_
  intro i S x
  apply (hres i S x).congr
  intro k
  letI := (c k).space
  letI := (c k).prob
  exact (delta_integral (c k).law (fun w => s k ∘ (c k).proj w)
    (c k).cylinder N (z k) i x).symm

end
end Transition.Band
#print axioms Transition.Band.CylinderSite.of_spin_residual
#print axioms Transition.Band.CylinderSite.of_cover_residual
