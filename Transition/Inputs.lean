import Transition.RootSpec
import Mathlib.Combinatorics.SimpleGraph.Acyclic

/-! External inputs in the exact specializations needed by the proof.
They are open propositions, never axioms. No imported result is asserted here. -/
namespace Transition
open P8Hardcore Real Filter
noncomputable section
open Classical
open scoped Sym2

def maximumSize {n : ℕ} (G : Graph n) :=
  Finset.univ.sup (fun X : State G => X.val.card)

/-- DSS Theorem 1 and (44), combined with the finite first-moment
comparison in §3. In units n/d the error is O(L²/d). -/
def SharpIndependence : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ᶠ d : ℕ in atTop,
    WithHighProbabilityDegree d fun n G =>
      ∀ s, Scale d s → s - C*(L d)^2/d ≤ maximumSize G / N n d

/-- Friedman, Thm 1 specialized to the 3 sqrt d bound at line 1405. -/
def FriedmanInput : Prop :=
  ∀ᶠ d : ℕ in atTop, WithHighProbabilityDegree d fun n G =>
    ∀ y : Fin n → ℝ, (∑ i, ((∑ j, if G.Adj i j then y j else 0) -
      (d:ℝ)*((∑ j, y j)/n))^2) ≤ 9*(d:ℝ)*∑ j, y j ^ 2

abbrev Stub (n d : ℕ) := Fin n × Fin d
abbrev Pairing (n d : ℕ) := {p : Stub n d → Stub n d //
  Function.Involutive p ∧ ∀ x, p x ≠ x}
def simple (n d : ℕ) (p : Pairing n d) :=
  (∀ x, (p.val x).1 ≠ x.1) ∧ ∀ i, Function.Injective (fun j => (p.val (i,j)).1)

/-- Janson Corollary 1.2, used only to condition the uniform pairing. -/
def SimplicityInput : Prop :=
  ∀ d : ℕ, ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop, Even (n*d) →
    c ≤ ((Finset.univ.filter (simple n d)).card:ℝ) / Fintype.card (Pairing n d)

/-- Chen-Yang-Yin-Zhang Thm 7 in §13, δ=1/20. -/
def TreeInput : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ m : ℕ, 0 < m → ∀ G : Graph m, G.IsTree →
    ∀ z : ℝ, 0 < z → z < (1-1/20)*exp 2 → c/m ≤ gap G z

def extFiber {n : ℕ} (G : Graph n) (B : Finset (Fin n)) (X : State G) :=
  Finset.univ.filter (fun Y : State G => Y.val \ B = X.val \ B)
def condSq {n : ℕ} (G : Graph n) (μ f : State G → ℝ) (B : Finset (Fin n))
    (X : State G) :=
  (∑ Y ∈ extFiber G B X, μ Y * (f Y)^2) / ∑ Y ∈ extFiber G B X, μ Y
def phiEnt {S : Type} [Fintype S] (μ u : S → ℝ) :=
  mean μ (fun x => u x * Real.log (u x)) - mean μ u * Real.log (mean μ u)
def blockLoss {n : ℕ} (G : Graph n) (μ f : State G → ℝ) (B : Finset (Fin n)) :=
  phiEnt μ (fun X => (f X)^2) - phiEnt μ (condSq G μ f B)

/-- CLV Lemma 2.5 as used after the spectral-independence argument in §9.
The graph has cyclomatic number at most one, with arbitrary bounded fields. -/
def BlockInput : Prop :=
  ∀ d : ℕ, 3 ≤ d → ∀ a : ℝ, 0 < a → a ≤ 1 →
    let q := min (1/(1+1.05:ℝ)) (a/(1.05+(1+1.05:ℝ)^d))
    ∀ α : ℝ, 0 < α → α < q^2/(4*(d:ℝ)^2) → ∃ C : ℝ, 0 < C ∧
    ∀ᶠ n : ℕ in atTop, ∀ G : Graph n, (∀ i, (G.neighborSet i).ncard ≤ d) →
    (∃ i j, (G.deleteEdges {s(i,j)}).IsAcyclic) →
    ∀ u : Fin n → ℝ, (∀ i, a ≤ u i ∧ u i ≤ 1.05) → ∀ f : State G → ℝ,
    let blocks := Finset.univ.powersetCard ⌈α*n⌉₊
    let μ := hardCore G u
    phiEnt μ (fun X => (f X)^2) ≤ C * ((∑ B ∈ blocks, blockLoss G μ f B) / blocks.card)
end
end Transition
