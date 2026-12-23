import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open scoped BigOperators

namespace P8Hardcore

noncomputable section

open Classical

abbrev Graph (n : ℕ) := SimpleGraph (Fin n)

abbrev RegularGraph (d n : ℕ) :=
  {G : Graph n // ∀ v, (G.neighborSet v).ncard = d}

/-- Uniform mass of a graph event. In the asymptotic statements only nonempty
ensembles can have mass tending to one. -/
def uniformProb (d n : ℕ) (event : Graph n → Prop) : ℝ :=
  ((Finset.univ.filter fun G : RegularGraph d n => event G.val).card : ℝ) /
    Fintype.card (RegularGraph d n)

/-- The degree is fixed before the limit along admissible sizes is taken. -/
def WithHighProbabilityAlong (admissible : ℕ → Prop) (d : ℕ)
    (event : ∀ n, Graph n → Prop) : Prop :=
  ∀ η : ℝ, 0 < η → ∃ N : ℕ, ∀ n : ℕ, N ≤ n → admissible n → d < n →
    1 - η ≤ uniformProb d n (event n)

/-- The original question takes the limit along even sizes. -/
abbrev WithHighProbability := WithHighProbabilityAlong Even

/-- The paper takes the limit along all sizes with even total degree. -/
abbrev WithHighProbabilityDegree (d : ℕ) := WithHighProbabilityAlong (fun n => Even (n * d)) d

abbrev State {V : Type*} (G : SimpleGraph V) :=
  {X : Finset V // G.IsIndepSet (X : Set V)}

variable {V : Type*} [Fintype V] (G : SimpleGraph V)

def emptyState : State G := ⟨∅, by simp [SimpleGraph.isIndepSet_iff]⟩

def weight (u : V → ℝ) (X : State G) : ℝ := ∏ v ∈ X.val, u v

def partition (u : V → ℝ) : ℝ := ∑ X : State G, weight G u X

def hardCore (u : V → ℝ) (X : State G) : ℝ := weight G u X / partition G u

theorem partition_pos (u : V → ℝ) (hu : ∀ v, 0 ≤ u v) :
    0 < partition G u := by
  classical
  have h := Finset.single_le_sum (f := weight G u)
    (fun (X : State G) (_ : X ∈ Finset.univ) => Finset.prod_nonneg fun v _ => hu v)
    (Finset.mem_univ (emptyState G))
  have h₁ : (1 : ℝ) ≤ partition G u := by simpa [partition, emptyState] using h
  linarith

theorem hardCore_sum (u : V → ℝ) (hu : ∀ v, 0 ≤ u v) :
    ∑ X, hardCore G u X = 1 := by
  simp only [hardCore, ← Finset.sum_div]; change partition G u / partition G u = 1
  exact div_self (partition_pos G u hu).ne'

theorem hardCore_pos (u : V → ℝ) (hu : ∀ v, 0 < u v) (X : State G) :
    0 < hardCore G u X :=
  div_pos (Finset.prod_pos fun v _ => hu v) (partition_pos G u fun v => (hu v).le)

def Available (X : State G) (v : V) : Prop :=
  v ∉ X.val ∧ G.IsIndepSet (↑(insert v X.val : Finset V) : Set V)

def insertState (X : State G) (v : V) (h : Available G X v) : State G :=
  ⟨insert v X.val, h.2⟩

def birthEnergy (u : V → ℝ) (f : State G → ℝ) : ℝ :=
  ∑ X, hardCore G u X * ∑ v, if h : Available G X v then
    u v * (f (insertState G X v h) - f X)^2 else 0

def eraseState (X : State G) (v : V) : State G :=
  ⟨X.val.erase v, X.property.mono (by
    intro w hw
    exact Finset.mem_of_mem_erase hw)⟩

def siteFiber (v : V) (X : State G) : Finset (State G) :=
  Finset.univ.filter fun Y => eraseState G Y v = eraseState G X v

/-- Positive-activity conditional probability on the fiber of the unchanged sites. -/
def siteKernel (u : V → ℝ) (v : V) (X Y : State G) : ℝ :=
  if Y ∈ siteFiber G v X then
    hardCore G u Y / ∑ W ∈ siteFiber G v X, hardCore G u W else 0

/-- The original discrete clock chooses one vertex at each step. At zero
activity the update is the continuous extension, deterministic erasure. -/
def heatBath (lam : ℝ) (X Y : State G) : ℝ :=
  (∑ v, if lam = 0 then (if eraseState G X v = Y then 1 else 0)
        else siteKernel G (fun _ => lam) v X Y) / Fintype.card V

def mean {S : Type*} [Fintype S] (μ f : S → ℝ) : ℝ := ∑ x, μ x * f x

def variance {S : Type*} [Fintype S] (μ f : S → ℝ) : ℝ :=
  mean μ fun x => (f x - mean μ f)^2

def step {S : Type*} [Fintype S] (P : S → S → ℝ) (f : S → ℝ) (x : S) : ℝ :=
  ∑ y, P x y * f y

def dirichlet {S : Type*} [Fintype S] (μ : S → ℝ) (P : S → S → ℝ)
    (f : S → ℝ) : ℝ :=
  mean μ fun x => f x * (f x - step P f x)

def spectralGap {S : Type*} [Fintype S] (μ : S → ℝ) (P : S → S → ℝ) : ℝ :=
  sInf {r | ∃ f, 0 < variance μ f ∧ r = dirichlet μ P f / variance μ f}

def evolve {S : Type*} [Fintype S] (P : S → S → ℝ) (q : S → ℝ) (y : S) : ℝ :=
  ∑ x, q x * P x y

def pointMass {S : Type*} (x : S) : S → ℝ := fun y => if x = y then 1 else 0

def totalVariation {S : Type*} [Fintype S] (q μ : S → ℝ) : ℝ :=
  (∑ x, |q x - μ x|) / 2

def HitsBy {V : Type*} [Fintype V] (G : SimpleGraph V) (lam ε B : ℝ) : Prop :=
  ∀ X : State G, ∃ t : ℕ, (t : ℝ) ≤ B ∧
    totalVariation ((evolve (heatBath G lam))^[t] (pointMass X))
      (hardCore G fun _ => lam) ≤ ε

def MixesBy {V : Type*} [Fintype V] (G : SimpleGraph V) (lam ε B : ℝ) : Prop :=
  ∃ t : ℕ, (t : ℝ) ≤ B ∧ ∀ X : State G,
    totalVariation ((evolve (heatBath G lam))^[t] (pointMass X))
      (hardCore G fun _ => lam) ≤ ε

def ell (d : ℕ) : ℝ := Real.log (Real.exp 1 * d)

def VarianceBound (u : V → ℝ) : Prop :=
  ∀ f : State G → ℝ, variance (hardCore G u) f ≤ 2 * birthEnergy G u f

/-- An embedding enumerates a vertex set, with adjacency pulled back from G. -/
def UniformVariance {n : ℕ} (G : Graph n) (τ : ℝ) : Prop :=
  ∀ (m : ℕ) (e : Fin m ↪ Fin n), ∀ u : Fin m → ℝ, (∀ v, 0 < u v ∧ u v ≤ τ) →
    VarianceBound (G.comap e) u

/-- The original polynomial-time target with fixed degree and activity.
The leading constant in the big-O may depend on these fixed parameters. -/
def OriginalProblem : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ C : ℝ, 0 < C ∧ ∃ D : ℕ, 0 < D ∧
    ∀ d ≥ D, ∀ lam : ℝ, 0 ≤ lam → lam ≤ (d : ℝ)^(-δ) →
      ∃ B : ℝ, 0 < B ∧ WithHighProbability d fun n G =>
        HitsBy G lam (1 / 4) (B * (n : ℝ)^C)

def OriginalQuadratic : Prop :=
  ∃ B : ℝ, 0 < B ∧ ∀ δ : ℝ, 0 < δ → ∃ D : ℕ, 0 < D ∧
    ∀ d ≥ D, WithHighProbability d fun n G =>
      ∀ lam : ℝ, 0 ≤ lam → lam ≤ (d : ℝ)^(-δ) →
        MixesBy G lam (1 / 4) (B * (n : ℝ)^2)

def Paper11OnGraph {n : ℕ} (G : Graph n) (d : ℕ) (c C Cd : ℝ) : Prop :=
  UniformVariance G (c / ell d) ∧
    ∀ lam : ℝ, 0 < lam → lam ≤ c / ell d →
      (2 * (n : ℝ) * (1 + lam))⁻¹ ≤
        spectralGap (hardCore G fun _ => lam) (heatBath G lam) ∧
      ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 2 →
        MixesBy G lam ε (C * ((n : ℝ) * Real.log (n / ε) + (n : ℝ)^2 * lam)) ∧
        MixesBy G lam ε (Cd * n * Real.log (n / ε))

/-- All activities, accuracies, and induced subgraphs use the same graph. -/
def PaperTheorem11 : Prop :=
  ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∃ D : ℕ, 0 < D ∧
    ∀ d ≥ D, ∃ Cd : ℝ, 0 < Cd ∧ WithHighProbabilityDegree d fun _ G =>
      Paper11OnGraph G d c C Cd

end

end P8Hardcore
