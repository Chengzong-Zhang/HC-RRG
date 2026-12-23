import Transition.RootSpec

namespace Transition.EscapeMarks
open Classical Finset Real
noncomputable section

def escapeScale (d : ℕ) (s : ℝ) := 0 < s ∧ log (exp 1*d/s) = s/2

def escapeTurn (d : ℕ) (s b : ℝ) :=
  let g (x : ℝ) := log d - log x + b - x - s * (exp (b-x)/(1+exp (b-x)))
  0 < b ∧ b < log 1.05 ∧
    (∀ x ∈ Set.Icc (1/log d) (4/log d), 0 ≤ g x) ∧
    ∃ x ∈ Set.Icc (1/log d) (4/log d), g x = 0

variable {n : ℕ} (G : SimpleGraph (Fin n))
abbrev Config := {X : Finset (Fin n) // G.IsIndepSet (↑X : Set (Fin n))}

def escapeMass (z : ℝ) (X : Config G) :=
  z^X.val.card / ∑ Y : Config G, z^Y.val.card

/-- A failed proposal leaves the site vacant. -/
def birthTarget (X : Config G) (v : Fin n) :=
  if ∀ j ∈ X.val, ¬ G.Adj v j then insert v (X.val.erase v) else X.val.erase v

def escapeKernel (z : ℝ) (X Y : Config G) : ℝ :=
  (∑ v : Fin n, ((if X.val.erase v = Y.val then 1 else 0) +
    z * (if birthTarget G X v = Y.val then 1 else 0))/(1+z))/n

def escapeSet (d : ℕ) (S : Finset (Fin n)) (X : Config G) :=
  ((X.val \ S).card : ℝ) ≤ 0.02*((n:ℝ)/d)*log d

def survival (d : ℕ) (z : ℝ) (S : Finset (Fin n)) : ℕ → Config G → ℝ
  | 0, X => if escapeSet G d S X then 1 else 0
  | t+1, X => if escapeSet G d S X then
      ∑ Y : Config G, escapeKernel G z X Y * survival d z S t Y else 0

def EscapeNative (d : ℕ) (γ q C : ℝ) :=
  ∀ s b : ℝ, escapeScale d s → escapeTurn d s b →
    ∀ z : ℝ, (d:ℝ)^(-0.01:ℝ) ≤ z → z ≤ exp (b-(d:ℝ)^(-0.2:ℝ)) →
    ∀ S : Finset (Fin n), G.IsIndepSet (↑S : Set (Fin n)) →
      ⌊(s-(d:ℝ)^(-0.33:ℝ))*((n:ℝ)/d)⌋₊ ≤ S.card →
      (∀ f : Config G → ℝ, (∀ X, ¬escapeSet G d S X → f X = 0) →
        γ * (∑ X, escapeMass G z X * (f X)^2) ≤
          ∑ X, escapeMass G z X * (f X * (f X - ∑ Y, escapeKernel G z X Y * f Y))) ∧
      ∀ X : Config G, survival G d z S ⌈C*n⌉₊ X ≤ exp (-q*n)

def EscapeSemantic : Prop :=
  ∃ D : ℕ, ∀ d ≥ D,
    (∃! s, escapeScale d s) ∧ (∀ s, escapeScale d s → ∃! b, escapeTurn d s b) ∧
    ∃ γ : ℝ, 0 < γ ∧ ∀ q : ℝ, 0 < q → ∃ C : ℝ, 0 < C ∧
    ∀ ε : ℝ, 0 < ε → ∃ n₀ : ℕ, ∀ n ≥ n₀, Even (n*d) → d < n →
      let Ω := {G : SimpleGraph (Fin n) // ∀ v, (G.neighborSet v).ncard = d}
      0 < Fintype.card Ω ∧
        1-ε ≤ ((univ.filter (fun G : Ω => EscapeNative G.val d γ q C)).card:ℝ)/Fintype.card Ω

end
end Transition.EscapeMarks
