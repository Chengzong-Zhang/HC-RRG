import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Combinatorics.SimpleGraph.Acyclic

namespace Transition.Band
noncomputable section
open Real Finset Classical Filter MeasureTheory
open scoped Topology

/-- The covering map is a local bijection at every tree vertex. Only
uniformity of the image of the root is needed, so the result also applies
to the independent uniform choices of forward bijections in R2. -/
structure GraphCover {V : Type} (T : SimpleGraph V) (o : V) {n : ℕ}
    (G : SimpleGraph (Fin n)) (s : Fin n → Bool) where
  W : Type
  m : MeasurableSpace W
  law : @Measure W m
  probability : @IsProbabilityMeasure W m law
  image : W → V → Fin n
  localBij : ∀ᵐ w ∂law, ∀ v, Set.BijOn (image w) (T.neighborSet v) (G.neighborSet (image w v))
  measurable : ∀ i, MeasurableSet[m] {w | image w o = i}
  uniform : ∀ i, (law {w | image w o = i}).toReal = 1/n
  cylinder : ∀ (S : Finset V) (x : ↑S → Bool),
    MeasurableSet[m] {w | (fun i : ↑S => s (image w i.val)) = x}

/-- The exterior is fixed. Only occupied sites inside S contribute to
the exponent. Every edge meeting S, including crossing edges, is checked. -/
def completion {V : Type} (T : SimpleGraph V) (l : ℝ)
    (S : Finset V) (s : V → Bool) (x : ↑S → Bool) :=
  let t := fun v => if h : v ∈ S then x ⟨v,h⟩ else s v
  if ∀ v ∈ S, ∀ u, T.Adj v u → ¬(t v = true ∧ t u = true) then
    l^(S.filter (fun v => t v = true)).card else 0

/-- Finite Gibbs specification, expressed with bounded exterior tests.
No port labels or extra marks are in the conditioning sigma algebra. -/
def TreeGibbs {V : Type} (T : SimpleGraph V) (ν : Measure (V → Bool)) (l : ℝ) :=
  ∀ (S : Finset V) (F : (↑S → Bool) → ℝ) (g : (V → Bool) → ℝ),
    Measurable[⨆ i, ⨆ _ : i ∉ S,
      MeasurableSpace.comap (fun s : V → Bool => s i) inferInstance] g →
    (∀ s, 0 ≤ g s ∧ g s ≤ 1) →
    (∫ s, (∑ x, completion T l S s x / (∑ y, completion T l S s y)*F x)*g s ∂ν) =
      ∫ s, F (fun i : ↑S => s i.val)*g s ∂ν

/-- Independent formulation of R2 Lemma critical-band on the usual
infinite regular tree, for weak limits specified by finite cylinders. -/
def CriticalBandSemantic : Prop :=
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
    (∀ (S : Finset V) (x : ↑S → Bool), Tendsto
      (fun k => ((c k).law {w | (fun i : ↑S => s k ((c k).image w i.val)) = x}).toReal)
      atTop (𝓝 ((ν {ω | (fun i : ↑S => ω i.val) = x}).toReal))) →
    ∀ l : ℝ, 1 ≤ l → l ≤ B → TreeGibbs T ν l →
    log d-22*log (log d) ≤ d*(ν {ω | ω o = true}).toReal ∧
      d*(ν {ω | ω o = true}).toReal ≤ 2*(l/(1+l))*log d+28*log (log d)

end
end Transition.Band
