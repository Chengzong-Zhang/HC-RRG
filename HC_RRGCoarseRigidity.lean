import Transition.CoarseSectionSemantic
import Transition.FixedActivitySemantic
import Transition.RateWeak

namespace HC_RRG

open Filter MeasureTheory P8Hardcore Transition
open scoped Topology

/-- A conclusion about all empirical Gibbs limits in the simultaneous graph event. -/
def GibbsLimitsHave (d : ℕ) (E : ∀ n, Graph n → Prop)
    (P : ∀ {V : Type}, SimpleGraph V → V → Measure (V → Bool) → ℝ → Prop) : Prop :=
  ∀ (V : Type) [Infinite V] (T : SimpleGraph V) (o : V), T.IsTree →
    (∀ v, (T.neighborSet v).ncard = d) →
    ∀ (n : ℕ → ℕ) (G : ∀ k, Graph (n k)),
      (∀ᶠ k in atTop, E (n k) (G k)) →
      ∀ (s : ∀ k, Fin (n k) → Bool) (cover : ∀ k, Band.GraphCover T o (G k) (s k))
        (ν : Measure (V → Bool)), IsProbabilityMeasure ν →
        Band.WeakSpinLimit cover ν →
        ∀ activity : ℝ, 1 / (2 * (d : ℝ)) ≤ activity →
          Band.TreeGibbs T ν activity → P T o ν activity

def ProfileConstraint (d : ℕ) (c : ℝ) {V : Type}
    (T : SimpleGraph V) (o : V) (ν : Measure (V → Bool)) (activity : ℝ) : Prop :=
  activity ≤ 1.05 → ¬ Native6.homogeneous T d ν activity →
    ∀ s : ℝ, 0 < s → Real.log (Real.exp 1 * d / s) = s / 2 →
      let b := Real.log activity
      ∃ x : ℝ, 0 < x ∧ x ≤ 0.15 ∧ b - x ≥ -0.1 ∧
        Real.log d - Real.log x + b - x - s * (Real.exp (b - x) / (1 + Real.exp (b - x)))
          ≤ (d : ℝ) ^ (-2 * c) ∧
        |d * ν.real {ω | ω o = true} - (Real.log d + b - Real.log x)|
          ≤ (d : ℝ) ^ (-2 * c)

def CoarseRigidityConclusion (d : ℕ) (c : ℝ) {V : Type}
    (T : SimpleGraph V) (ν : Measure (V → Bool)) (activity : ℝ) : Prop :=
  ∀ s bStar : ℝ, 0 < s → Real.log (Real.exp 1 * d / s) = s / 2 →
    Relaxed.Native51.critical d s 1 bStar →
    activity ≤ Real.exp (bStar - (d : ℝ) ^ (-c)) →
    Native6.homogeneous T d ν activity

/-- Lemma C.1 and Theorem C.2 hold with the same exponent and graph events. -/
theorem coarseRigidityAndProfile :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ d : ℕ in atTop,
      ∃ E : ∀ n, Graph n → Prop, Native11.graphEvent d E ∧
        GibbsLimitsHave d E (fun T o ν a => ProfileConstraint d c T o ν a) ∧
        GibbsLimitsHave d E (fun T _ ν a => CoarseRigidityConclusion d c T ν a) := by
  obtain ⟨c, hc, hDegree⟩ := coarse_section_semantic_proved
  refine ⟨c, hc, hDegree.mono ?_⟩
  intro d hd
  obtain ⟨E, hE, hRigid, hProfile⟩ := hd
  exact ⟨E, hE.2.2.2, hProfile, hRigid⟩

theorem profileConstraint :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ d : ℕ in atTop,
      ∃ E : ∀ n, Graph n → Prop, Native11.graphEvent d E ∧
        GibbsLimitsHave d E (fun T o ν a => ProfileConstraint d c T o ν a) := by
  obtain ⟨c, hc, hDegree⟩ := coarseRigidityAndProfile
  exact ⟨c, hc, hDegree.mono fun _ ⟨E, hE, hProfile, _⟩ => ⟨E, hE, hProfile⟩⟩

theorem coarseRigidity :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ d : ℕ in atTop,
      ∃ E : ∀ n, Graph n → Prop, Native11.graphEvent d E ∧
        GibbsLimitsHave d E (fun T _ ν a => CoarseRigidityConclusion d c T ν a) := by
  obtain ⟨c, hc, hDegree⟩ := coarseRigidityAndProfile
  exact ⟨c, hc, hDegree.mono fun _ ⟨E, hE, _, hRigid⟩ => ⟨E, hE, hRigid⟩⟩

end HC_RRG

#print axioms HC_RRG.coarseRigidityAndProfile
