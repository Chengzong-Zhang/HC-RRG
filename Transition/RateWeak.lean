import Transition.RateBandSemantic
import Transition.RateGibbsBand

namespace Transition.Band
noncomputable section
open Real Finset Classical Filter MeasureTheory
open scoped Topology
variable {V : Type} {T : SimpleGraph V} {o : V} {ν : Measure (V → Bool)}
  {n : ℕ → ℕ} {G : ∀ k, SimpleGraph (Fin (n k))}
  {s : ∀ k, Fin (n k) → Bool} {c : ∀ k, GraphCover T o (G k) (s k)}

/-- Convergence against continuous tests taking values in [0,1] for
the product topology on the space of spin configurations. -/
def WeakSpinLimit (c : ∀ k, GraphCover T o (G k) (s k)) (ν : Measure (V → Bool)) :=
  ∀ f : (V → Bool) → ℝ, Continuous f → (∀ x, 0 ≤ f x ∧ f x ≤ 1) →
    Tendsto (fun k => ∫ w, f (s k ∘ (c k).image w) ∂(c k).law)
      atTop (𝓝 (∫ x, f x ∂ν))

theorem WeakSpinLimit.cylinder (h : WeakSpinLimit c ν) [IsProbabilityMeasure ν]
    (S : Finset V) (x : ↑S → Bool) :
    Tendsto (fun k => ((c k).law {w | (fun i : ↑S => s k ((c k).image w i.val)) = x}).toReal)
      atTop (𝓝 ((ν {ω | (fun i : ↑S => ω i.val) = x}).toReal)) := by
  let f := fun t => if readSpin S t = x then (1:ℝ) else 0
  have hf : Continuous f := by
    have hc : Continuous (readSpin S) := continuous_pi fun i => continuous_apply i.val
    exact (continuous_of_discreteTopology (f:=fun y : ↑S → Bool =>
      if y = x then (1:ℝ) else 0)).comp hc
  have hh := h f hf (fun _ => by unfold f; split <;> norm_num)
  have he {W : Type} [MeasurableSpace W] (μ : Measure W) [IsProbabilityMeasure μ]
      (y : W → V → Bool) (hm : MeasurableSet {w | readSpin S (y w) = x}) :
      (∫ w, f (y w) ∂μ) = (μ {w | readSpin S (y w) = x}).toReal := by
    have hu : (fun w => f (y w)) =
        Set.indicator {w | readSpin S (y w) = x} (fun _ => (1:ℝ)) := by
      funext w
      simp [f,Set.indicator]
    rw [hu,integral_indicator hm,setIntegral_const,smul_eq_mul,mul_one]
    rfl
  have he' : (∫ t, f t ∂ν) = (ν {t | readSpin S t = x}).toReal :=
    he ν id (read_measurable S x)
  rw [he'] at hh
  refine hh.congr (fun k => ?_)
  letI := (c k).m
  letI := (c k).probability
  exact he (c k).law (fun w => s k ∘ (c k).image w) ((c k).cylinder S x)

def CriticalBandWeak : Prop :=
  ∀ B : ℝ, 1 < B → ∃ D : ℕ, ∀ d ≥ D,
  ∃ E : ∀ n, SimpleGraph (Fin n) → Prop,
  (∀ ε : ℝ, 0 < ε → ∃ n₀ : ℕ, ∀ m ≥ n₀, Even (m*d) → d < m →
    let Ω := {H : SimpleGraph (Fin m) // ∀ v, (H.neighborSet v).ncard = d}
    0 < Fintype.card Ω ∧ 1-ε ≤ ((univ.filter (fun H : Ω => E m H.val)).card:ℝ)/Fintype.card Ω) ∧
  ∀ (V : Type) [Infinite V] (T : SimpleGraph V) (o : V), T.IsTree →
    (∀ v, (T.neighborSet v).ncard = d) →
    ∀ (n : ℕ → ℕ) (G : ∀ k, SimpleGraph (Fin (n k))),
    (∀ᶠ k in atTop, E (n k) (G k)) →
    ∀ (s : ∀ k, Fin (n k) → Bool) (c : ∀ k, GraphCover T o (G k) (s k))
      (ν : Measure (V → Bool)), IsProbabilityMeasure ν →
    WeakSpinLimit c ν →
    ∀ l : ℝ, 1 ≤ l → l ≤ B → TreeGibbs T ν l →
    log d-22*log (log d) ≤ d*(ν {ω | ω o = true}).toReal ∧
      d*(ν {ω | ω o = true}).toReal ≤ 2*(l/(1+l))*log d+28*log (log d)


theorem CriticalBandSemantic.weak (h : CriticalBandSemantic) : CriticalBandWeak := by
  intro B hB
  obtain ⟨D,hD⟩ := h B hB
  refine ⟨D,fun d hd => ?_⟩
  obtain ⟨E,he,hh⟩ := hD d hd
  refine ⟨E,he,?_⟩
  intro V _ T o ht hreg n G hg s c ν hν hlim
  exact hh V T o ht hreg n G hg s c ν hν hlim.cylinder

end
end Transition.Band
#print axioms Transition.Band.WeakSpinLimit.cylinder
