import Transition.RateFiniteDLR
import Transition.RateShellBand

namespace Transition.Band
noncomputable section
open P8Hardcore Real Finset Filter Classical MeasureTheory Empirical
variable {d : ℕ} {l : ℝ} {Ω : Type} [MeasurableSpace Ω] {ν : Measure Ω} [IsProbabilityMeasure ν]

/-- Even stages condition on a ball centered at the site of interest.
Odd stages use a larger ball centered at the original root. -/
def readAt (k : ℕ) (i : Option (Fin d)) := if k%2 = 0 then none else i

structure Balls (ν : Measure Ω) (d : ℕ) (l : ℝ) (hl : 0 ≤ l) where
  A : ℕ → Type
  fin : ∀ k, Fintype (A k)
  spin : Option (Fin d) → Ω → ℝ
  exterior : Option (Fin d) → ℕ → MeasurableSpace Ω
  sub : ∀ i k, exterior i k ≤ ‹MeasurableSpace Ω›
  nested : ∀ i k, exterior i (k+1) ≤ exterior i k
  branches : ∀ k, Option (Fin d) → Ω → @Ball d (A k) (fin k)
  obs : ∀ k, Option (Fin d) → Ω → BallState d (A k)
  common : ∀ k i, branches (2*k+1) i = branches (2*k+1) none
  reads : ∀ k i ω, ballBit (readAt k i) (obs k i ω) = spin i ω
  dlr : ∀ k i, letI := fin k; BallDLR ν (exterior i k) l hl (branches k i) (obs k i)

variable {hl : 0 ≤ l}

def Balls.eval (b : Balls ν d l hl) (k : ℕ) (i : Option (Fin d)) (ω : Ω) :=
  letI := b.fin k
  coord (ballStar l hl (b.branches k i ω)) (readAt k i)

def Balls.field (b : Balls ν d l hl) (k : ℕ) (ω : Ω) : Star d :=
  (b.eval k none ω,fun j => b.eval k (some j) ω)

theorem Balls.coord_eval (b : Balls ν d l hl) (k : ℕ) (ω : Ω) (i : Option (Fin d)) :
    coord (b.field k ω) i = b.eval k i ω := by cases i <;> rfl

theorem Balls.shell (b : Balls ν d l hl) : Shell ν b.spin b.exterior b.field := by
  refine ⟨?_,b.sub,fun i => antitone_nat_of_succ_le (b.nested i),?_,?_⟩
  · intro k ω i
    letI := b.fin k
    rw [b.coord_eval]
    exact ball_range hl (b.branches k i ω) _
  · intro i k
    letI := b.fin k
    simp_rw [b.coord_eval]
    exact (b.dlr k i).adapted _
  · intro i k g hg hg'
    letI := b.fin k
    simp_rw [b.coord_eval]
    simpa only [b.reads] using (b.dlr k i).conditional (readAt k i) g hg hg'

theorem Balls.aligned (b : Balls ν d l hl) (hd : 0 < d) (hpos : 0 < l)
    (k : ℕ) (ω : Ω) : Aligned l (b.field (2*k+1) ω) := by
  letI := b.fin (2*k+1)
  have hr (i : Option (Fin d)) : readAt (2*k+1) i = i :=
    if_neg (by omega)
  have he : b.field (2*k+1) ω = ballStar l hl (b.branches (2*k+1) none ω) := by
    apply Prod.ext
    · change b.eval (2*k+1) none ω = _
      rw [eval,hr]
      rfl
    · funext j
      change b.eval (2*k+1) (some j) ω = _
      rw [eval,hr,b.common k (some j)]
      rfl
  rw [he]
  exact finite_tree_aligned hd hpos _

theorem finite_ball_band {n : ℕ → ℕ} {G : ∀ k, Graph (n k)} {B : ℝ}
    (hd : 0 < d) (hL : 100 ≤ L d)
    (r : RateHighReady d B) (hl₁ : 1 ≤ l) (hlB : l ≤ B)
    (hg : ∀ᶠ k in atTop, Event d (n k) (G k))
    (ports : ∀ k, Fin (n k) → Fin d → Fin (n k)) (hp : ∀ k, Ports (G k) (ports k))
    (X : ∀ k, State (G k)) (a : ∀ r, Ω → PortPattern d r)
    (ha : PortLimit G ports X ν a)
    (b : Balls ν d l hl)
    (f : ∀ r, PortPattern d r → ℝ) (hf : ∀ r i, 0 ≤ f r i ∧ f r i ≤ 1)
    (R : ℕ → ℕ)
    (hlocal : ∀ k, ∀ᵐ ω ∂ν, b.field (2*k) ω = factorStar (f (R k)) (a (R k+1) ω)) :
    L d-22*log (L d) ≤ d*(∫ ω, b.spin none ω ∂ν) ∧
      d*(∫ ω, b.spin none ω ∂ν) ≤ 2*(l/(1+l))*L d+28*log (L d) :=
  shell_band hd hL r hl₁ hlB hg ports hp X a ha f hf R b.shell hlocal
    (fun k => Eventually.of_forall (b.aligned hd (by linarith) k))

end
end Transition.Band
#print axioms Transition.Band.finite_ball_band
