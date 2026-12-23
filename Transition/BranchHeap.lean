import Transition.BranchCubeSharp
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
import Mathlib.MeasureTheory.Function.LpSpace.Basic
namespace Transition.BranchHeap
open Classical MeasureTheory BranchCube
open scoped ENNReal
noncomputable section

variable {Ω : Type} [m : MeasurableSpace Ω]
abbrev History (b k : ℕ) := Fin k → Cube b

def packet (b : ℕ) (spin : Ω → ℕ → Bool) (k : ℕ) (x : Ω) : Cube b :=
  fun i => spin x (b*k+i.val)

def past (b : ℕ) (spin : Ω → ℕ → Bool) (k : ℕ) (x : Ω) : History b k :=
  fun i => packet b spin i.val x

def free {b k : ℕ} (h : History b k) : Prop :=
  ∀ j : Fin k, ∀ i : Fin b, b*j.val+i.val+1 = k → h j i = false

def legal (b : ℕ) (spin : Ω → ℕ → Bool) (v : ℕ) : Set Ω :=
  {x | spin x v = false ∧ (∀ u, ∀ j : Fin b, b*(u+1)+j.val = v → spin x u = false) ∧
    packet b spin (v+1) x = fun _ => false}

structure Labels (Ω : Type) where
  sets : MeasurableSpace Ω

def revealed (M : Labels Ω) (spin : Ω → ℕ → Bool) : MeasurableSpace Ω :=
  M.sets ⊔ MeasurableSpace.comap spin inferInstance

structure Law (b : ℕ) (l q : ℝ) (μ : Measure Ω) (M : Labels Ω)
    (spin : Ω → ℕ → Bool) (T : ℕ → Ω → Ω) : Prop where
  sub : M.sets ≤ m
  read : Measurable spin
  toggle : ∀ v, Measurable (T v)
  inv : ∀ S, MeasurableSet[M.sets] S → ∀ v, ∀ᵐ x ∂μ, T v x ∈ S ↔ x ∈ S
  untouched : ∀ v, ∀ᵐ x ∂μ, ∀ w, w ≠ v → spin (T v x) w = spin x w
  death : ∀ v, (μ.restrict {x | spin x v = true}).map (T v) =
    ENNReal.ofReal l • μ.restrict (legal b spin v)
  markov : ∀ S, MeasurableSet[M.sets] S → ∀ k, ∀ h : History b k, ∀ y : Cube b,
    μ.real (S ∩ {x | past b spin k x = h} ∩ {x | packet b spin k x = y}) =
      μ.real (S ∩ {x | past b spin k x = h}) * mass b (if free h then q else 0) y

def dirichlet (μ : Measure Ω) (spin : Ω → ℕ → Bool) (T : ℕ → Ω → Ω) (f : Ω → ℝ) :=
  ∑' v : ℕ, ∫⁻ x in {x | spin x v = true}, ENNReal.ofReal ((f x-f (T v x))^2) ∂μ

def SharpTrace : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ B : ℕ, ∀ b ≥ B, ∀ l q : ℝ, 0 < l → l ≤ 1.05 →
    0 < q → q < 1 → l*(1-q)^(b+1) = q →
    ∀ {Ω : Type} [m : MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
      (M : Labels Ω) (spin : Ω → ℕ → Bool) (T : ℕ → Ω → Ω),
    Law b l q μ M spin T → ∀ f : Ω → ℝ, Measurable f → MemLp f 2 μ →
      AEStronglyMeasurable[revealed M spin] f μ →
      (∀ S, MeasurableSet[M.sets] S → (∫ x in S, f x ∂μ) = 0) →
      (∫⁻ x in {x | packet b spin 0 x = fun _ => false}, ENNReal.ofReal ((f x)^2) ∂μ) ≤
        ENNReal.ofReal (if l < 1/(Real.log (b+1))^2 then 4 else (1+ε)/Real.log (b+1)) *
          dirichlet μ spin T f

end
end Transition.BranchHeap
