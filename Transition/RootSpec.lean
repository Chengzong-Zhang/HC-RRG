import P8Hardcore.Energy
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Integral

/-! Frozen R2, 10b5cc0f. These propositions are targets, not hypotheses of any
    final theorem. A lower bound universally quantifies over eligible integer
    times, so is true for infinite mixing time. -/
namespace Transition
open P8Hardcore Real Filter
open scoped Topology
noncomputable section
open Classical

def L (d : ℕ) := Real.log d
def N (n d : ℕ) : ℝ := (n : ℝ) / d
def I (z : ℝ) := Real.log ((1+z)^2/(4*z))
def h (x : ℝ) := exp x / (1+exp x)
def Scale (d : ℕ) (s : ℝ) := 0 < s ∧ Real.log (exp 1 * d / s) = s/2
def slope (d : ℕ) (s x b : ℝ) := L d - Real.log x + b - x - s * h (b-x)
def Turn (d : ℕ) (s b : ℝ) : Prop :=
  0 < b ∧ b < Real.log 1.05 ∧
  (∀ x ∈ Set.Icc (1/L d) (4/L d), 0 ≤ slope d s x b) ∧
  ∃ x ∈ Set.Icc (1/L d) (4/L d), slope d s x b = 0
def Thresholds : Prop :=
  ∀ᶠ d : ℕ in atTop, (∃! s, Scale d s) ∧
    ∀ s, Scale d s → ∃! b, Turn d s b
def barrier (d : ℕ) (s b : ℝ) :=
  ∫ x in (0:ℝ)..(0.09:ℝ), max (-slope d s x b) 0
def power (d : ℕ) (p : ℝ) := (d:ℝ) ^ p
def width (d : ℕ) := power d (-(1/3)) * (L d) ^ (-(2/3):ℝ)
def height (d : ℕ) (v : ℝ) := Real.sqrt (L d) * v ^ (1.5:ℝ)
def shift (d : ℕ) (c b : ℝ) :=
  if b ≤ 5 * Real.log (L d) / L d then power d (-0.2405) else power d (-2*c)

variable {n : ℕ} (G : Graph n)
abbrev law (z : ℝ) := hardCore G (fun _ => z)
abbrev gap (z : ℝ) := spectralGap (law G z) (heatBath G z)
def distAt (z : ℝ) (t : ℕ) (X : State G) :=
  totalVariation ((evolve (heatBath G z))^[t] (pointMass X)) (law G z)
def Hit {S : Type} [Fintype S] (μ : S → ℝ) (P : S → S → ℝ) (ε : ℝ) (t : ℕ) :=
  ∀ X, totalVariation ((evolve P)^[t] (pointMass X)) μ ≤ ε
def First (z ε : ℝ) (t : ℕ) :=
  Hit (law G z) (heatBath G z) ε t ∧ ∀ j < t, ¬Hit (law G z) (heatBath G z) ε j
def Fast (z a A : ℝ) :=
  ∀ ε : ℝ, 0 < ε → ε ≤ 1/2 → ∃ t, First G z ε t ∧
    a * n * Real.log (n/ε) ≤ t ∧ (t:ℝ) ≤ A * n * Real.log (n/ε)
def ExactFast : Prop :=
  ∀ᶠ d : ℕ in atTop, ∃ a A : ℝ, 0 < a ∧ 0 < A ∧
    WithHighProbabilityDegree d fun _ H => ∀ z : ℝ, 0 < z → z ≤ 1 → Fast H z a A
def MaxStart (d : ℕ) (z r c : ℝ) :=
  ∀ X : State G, (∀ Y : State G, Y.val.card ≤ X.val.card) →
    1 - exp (-c * N n d * L d) ≤ distAt G z ⌈exp (r * N n d * L d)⌉₊ X
def FixedSlow : Prop :=
  ∀ z : ℝ, 1 < z → ∀ r : ℝ, 0 < r → r < I z → ∃ c : ℝ, 0 < c ∧
    ∀ R : ℝ, I z < R → ∀ᶠ d : ℕ in atTop, WithHighProbabilityDegree d fun m H =>
      MaxStart H d z r c ∧ ∃ t, First H z (1/4) t ∧
        exp (r*N m d*L d) ≤ t ∧ (t:ℝ) ≤ exp (R*N m d*L d)
def Theorem11 := ExactFast ∧ FixedSlow
def P8Positive : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ D : ℕ, 0 < D ∧ ∀ d ≥ D, ∃ C : ℝ, 0 < C ∧
    WithHighProbability d fun m H => ∀ z : ℝ, 0 < z → z ≤ power d (-δ) →
      ∃ t : ℕ, (t:ℝ) ≤ C * (m:ℝ)^2 ∧ Hit (law H z) (heatBath H z) (1/4) t
def entropySq (z : ℝ) (f : State G → ℝ) :=
  mean (law G z) (fun X => f X ^ 2 * Real.log (f X ^ 2)) -
  normSq (law G z) f * Real.log (normSq (law G z) f)
def FastWindow (d : ℕ) (b₁ a A : ℝ) :=
  ∀ b : ℝ, b ≤ b₁ - power d (-0.24) →
    Fast G (exp b) a A ∧ a/n ≤ gap G (exp b) ∧ gap G (exp b) ≤ A/n ∧
    (1/(2*(d:ℝ)) ≤ exp b → ∀ f, entropySq G (exp b) f ≤
      A * birthEnergy G (fun _ => exp b) f)
def Theorem12 := Thresholds ∧ ∀ᶠ d : ℕ in atTop, ∃ a A : ℝ, 0 < a ∧ 0 < A ∧
  WithHighProbabilityDegree d fun _ H => ∀ s b₁, Scale d s → Turn d s b₁ →
    FastWindow H d b₁ a A

def SlowWindow (d : ℕ) (b₁ K c c' : ℝ) :=
  ∀ v : ℝ, K * width d ≤ v → v ≤ 0.01/L d → ∀ b : ℝ, b₁ + v ≤ b →
  ∀ P : State G → State G → ℝ, IsKernel P → evolve P (law G (exp b)) = law G (exp b) →
    (∀ X Y, 0 < P X Y →
      (((X.val \ Y.val).card + (Y.val \ X.val).card : ℕ) : ℝ) ≤
        c' * Real.sqrt (v/L d) * N n d) →
    (∀ t, Hit (law G (exp b)) P (1/4) t → exp (c * N n d * height d v) ≤ t) ∧
    (IsReversible (law G (exp b)) P →
      spectralGap (law G (exp b)) P ≤ exp (-c * N n d * height d v))
def Rates (d : ℕ) (b : ℝ) (test : ℝ → Prop) :=
  0 < gap G (exp b) ∧ ∃ t, First G (exp b) (1/4) t ∧ 0 < t ∧
    test (Real.log t / N n d) ∧ test (Real.log (1/gap G (exp b)) / N n d)
def Match (d : ℕ) (s b₁ η τ : ℝ) :=
  ∀ b : ℝ, b₁ + power d (-0.24) ≤ b → b ≤ Real.log 1.05 →
    Rates G d b (fun y => |y - barrier d s b| ≤ η * barrier d s b + τ)
def ThreeHalves : Prop :=
  ∀ (s b₁ v : ℕ → ℝ), (∀ᶠ d in atTop, Scale d (s d) ∧ Turn d (s d) (b₁ d) ∧
    power d (-0.24) ≤ v d) → Tendsto (fun d => L d * v d) atTop (𝓝 0) →
    Tendsto (fun d => barrier d (s d) (b₁ d + v d) / height d (v d)) atTop (𝓝 (4/3))
def Theorem13 := Thresholds ∧ ThreeHalves ∧
  ∃ K c c' : ℝ, 0 < K ∧ 0 < c ∧ 0 < c' ∧
    ∃ η : ℕ → ℝ, Tendsto η atTop (𝓝 0) ∧ ∀ᶠ d : ℕ in atTop,
      ∃ τ : ℕ → ℝ, Tendsto τ atTop (𝓝 0) ∧ WithHighProbabilityDegree d fun m H =>
        ∀ s b₁, Scale d s → Turn d s b₁ →
          SlowWindow H d b₁ K c c' ∧ Match H d s b₁ (η d) (τ m)
def Theorem192 := Thresholds ∧ ∃ c C : ℝ, 0 < c ∧ c < 0.01 ∧ 0 < C ∧
  ∃ η : ℕ → ℝ, Tendsto η atTop (𝓝 0) ∧ ∀ᶠ d : ℕ in atTop,
    ∃ τ : ℕ → ℝ, Tendsto τ atTop (𝓝 0) ∧ WithHighProbabilityDegree d fun m H =>
      ∀ s b₁, Scale d s → Turn d s b₁ →
      Match H d s b₁ (η d) (τ m) ∧
      ∀ b : ℝ, 0 ≤ b → b ≤ Real.log 1.05 → Rates H d b fun y =>
        barrier d s b - C * power d (-0.302) - τ m ≤ y ∧
        y ≤ barrier d s (b + shift d c b) +
          3 * shift d c b * max (b-b₁+shift d c b) 0 + τ m
def Theorem201 : Prop :=
  (∀ B : ℝ, 1 < B → ∃ C : ℝ, 0 < C ∧ ∀ᶠ d : ℕ in atTop,
    WithHighProbabilityDegree d fun _ H => ∀ z : ℝ, 1 ≤ z → z ≤ B →
      Rates H d (Real.log z) (fun y => |y - L d * I z| ≤ C * (1 + Real.log z * Real.log (L d)))) ∧
  (∀ z : ℝ, 1 < z → ∀ r : ℝ, 0 < r → r < I z → ∃ c : ℝ, 0 < c ∧
    ∀ᶠ d : ℕ in atTop, WithHighProbabilityDegree d fun _ H => MaxStart H d z r c)

def inRegion (d : ℕ) (S X : State G) :=
  ((X.val \ S.val).card : ℝ) ≤ 0.02 * N n d * L d
def stay (d : ℕ) (z : ℝ) (S : State G) : ℕ → State G → ℝ
  | 0, X => if inRegion G d S X then 1 else 0
  | t+1, X => if inRegion G d S X then
      step (heatBath G z) (stay d z S t) X else 0
def Escape := Thresholds ∧ ∀ᶠ d : ℕ in atTop, ∃ γ : ℝ, 0 < γ ∧
  ∀ q : ℝ, 0 < q → ∃ C : ℝ, 0 < C ∧ WithHighProbabilityDegree d fun m H =>
    ∀ s b₁, Scale d s → Turn d s b₁ →
    ∀ z : ℝ, power d (-0.01) ≤ z → z ≤ exp (b₁ - power d (-0.2)) →
    ∀ S : State H, ⌊(s - power d (-0.33))*N m d⌋₊ ≤ S.val.card →
      (∀ f, (∀ X, ¬inRegion H d S X → f X = 0) →
        γ * normSq (law H z) f ≤ dirichlet (law H z) (heatBath H z) f) ∧
      ∀ X, stay H d z S ⌈C*m⌉₊ X ≤ exp (-q*m)
def RootSpec := Theorem11 ∧ Theorem12 ∧ Theorem13 ∧ Theorem192 ∧ Theorem201 ∧ Escape ∧ P8Positive
end
end Transition
