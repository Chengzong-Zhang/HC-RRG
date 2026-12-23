import Transition.RateWeak
import Transition.RootSpec
namespace Transition
noncomputable section
open Real Finset Classical Filter MeasureTheory Band

/-- All directed-edge transition probabilities, including zero-probability
parent-side cylinders. The path condition removes exactly the child half-tree. -/
def TreeMarkovLaw {V : Type} (T : SimpleGraph V) (d : ℕ) (ν : Measure (V → Bool)) (l : ℝ) :=
  ∃ q : ℝ, 0 < q ∧ q < 1/2 ∧ q = l*(1-q)*(1-q/(1-q))^d ∧
    ∀ w : V, (ν {ω | ω w = true}).toReal = q ∧
    ∀ u : V, ∀ h : T.Adj w u, ∀ S : Finset V, ∀ hw : w ∈ S,
      (∀ z ∈ S, ∀ p : T.Walk u z, ¬(SimpleGraph.Walk.cons h p).IsPath) →
    ∀ (y : ↑S → Bool) (c : Bool),
      let a := if y ⟨w,hw⟩ then 0 else q/(1-q)
      (ν {ω | (∀ j : ↑S, ω j = y j) ∧ ω u = c}).toReal =
        (ν {ω | ∀ j : ↑S, ω j = y j}).toReal * (if c then a else 1-a)

def GraphSequenceProperty (d : ℕ) (E : ∀ m, SimpleGraph (Fin m) → Prop)
    (P : ∀ {V : Type}, SimpleGraph V → V → Measure (V → Bool) → ℝ → Prop) :=
  ∀ (V : Type) [Infinite V] (T : SimpleGraph V) (o : V), T.IsTree →
    (∀ v, (T.neighborSet v).ncard = d) →
    ∀ (n : ℕ → ℕ) (G : ∀ k, SimpleGraph (Fin (n k))),
    (∀ᶠ k in atTop, E (n k) (G k)) →
    ∀ (s : ∀ k, Fin (n k) → Bool) (a : ∀ k, GraphCover T o (G k) (s k))
      (ν : Measure (V → Bool)), IsProbabilityMeasure ν →
    WeakSpinLimit a ν →
    ∀ l : ℝ, 1/(2*(d:ℝ)) ≤ l → TreeGibbs T ν l → P T o ν l

def Rigid61 (d : ℕ) (c : ℝ) (E : ∀ m, SimpleGraph (Fin m) → Prop) :=
  GraphSequenceProperty d E (fun T _ ν l =>
    ∀ s b₁, Scale d s → Turn d s b₁ → l ≤ exp (b₁-(d:ℝ)^(-c)) →
      TreeMarkovLaw T d ν l)

def Profile62 (d : ℕ) (c : ℝ) (E : ∀ m, SimpleGraph (Fin m) → Prop) :=
  GraphSequenceProperty d E (fun T o ν l =>
    l ≤ 1.05 → ¬TreeMarkovLaw T d ν l → ∀ s, Scale d s →
      ∃ x : ℝ, 0 < x ∧ x ≤ 0.15 ∧ -0.1 ≤ log l-x ∧
        log d-log x+log l-x-s*(exp (log l-x)/(1+exp (log l-x))) ≤ (d:ℝ)^(-2*c) ∧
        |d*(ν {ω | ω o = true}).toReal-(log d+log l-log x)| ≤ (d:ℝ)^(-2*c))

def CoarseEvents (d : ℕ) (E : ∀ m, SimpleGraph (Fin m) → Prop) :=
  0 < d ∧ ((∃! s, Scale d s) ∧ ∀ s, Scale d s → ∃! b₁, Turn d s b₁) ∧
  ∀ ε : ℝ, 0 < ε → ∃ n₀ : ℕ, ∀ m ≥ n₀, Even (m*d) → d < m →
    let Ω := {H : SimpleGraph (Fin m) // ∀ v, (H.neighborSet v).ncard = d}
    0 < Fintype.card Ω ∧ 1-ε ≤ ((univ.filter (fun H : Ω => E m H.val)).card:ℝ)/Fintype.card Ω

def Theorem61 : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∃ D : ℕ, ∀ d ≥ D,
    ∃ E, CoarseEvents d E ∧ Rigid61 d c E

def Lemma62 : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∃ D : ℕ, ∀ d ≥ D,
    ∃ E, CoarseEvents d E ∧ Profile62 d c E

def CoarseSection : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∃ D : ℕ, ∀ d ≥ D,
    ∃ E, CoarseEvents d E ∧ Rigid61 d c E ∧ Profile62 d c E

end
end Transition
#print axioms Transition.Theorem61
#print axioms Transition.Lemma62
