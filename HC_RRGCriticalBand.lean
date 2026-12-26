import Transition.FixedActivitySemantic
import Transition.RateBandRoot

namespace HC_RRG

open Filter MeasureTheory P8Hardcore Transition
open scoped Topology

/-- Hexagon Lemma I.2. The graph event works for the entire activity interval.
The bounds hold even for covers specified by a uniform root and local bijections,
which include the empirical covers formed by uniform forward bijections. -/
def CriticalOccupancyBand : Prop :=
  ∀ B : ℝ, 1 < B → ∃ lowerError upperError : ℝ, 0 < lowerError ∧ 0 < upperError ∧
    ∀ᶠ d : ℕ in atTop,
      ∃ E : ∀ n, Graph n → Prop, Native11.graphEvent d E ∧
        ∀ (V : Type) [Infinite V] (T : SimpleGraph V) (o : V), T.IsTree →
          (∀ v, (T.neighborSet v).ncard = d) →
          ∀ (n : ℕ → ℕ) (G : ∀ k, Graph (n k)),
            (∀ᶠ k in atTop, E (n k) (G k)) →
            ∀ (s : ∀ k, Fin (n k) → Bool)
              (c : ∀ k, Band.GraphCover T o (G k) (s k))
              (ν : Measure (V → Bool)), IsProbabilityMeasure ν →
              Band.WeakSpinLimit c ν →
              ∀ activity : ℝ, 1 ≤ activity → activity ≤ B → Band.TreeGibbs T ν activity →
                let L := Real.log d
                let ℓ := Real.log L
                let p := (ν {x | x o = true}).toReal
                L - lowerError * ℓ ≤ d * p ∧
                  d * p ≤ 2 * (activity / (1 + activity)) * L + upperError * ℓ

theorem criticalOccupancyBand : CriticalOccupancyBand := by
  intro B hB
  obtain ⟨D, hD⟩ := Band.critical_band_weak_proved B hB
  refine ⟨22, 28, by norm_num, by norm_num, eventually_atTop.2 ⟨D, ?_⟩⟩
  intro d hd
  obtain ⟨E, hE, hBand⟩ := hD d hd
  exact ⟨E, hE, hBand⟩

end HC_RRG

#print axioms HC_RRG.criticalOccupancyBand
