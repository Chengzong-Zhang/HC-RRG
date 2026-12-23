import Transition.RatePosterior
import Transition.RateShell
import Transition.Inputs

namespace Transition.Band
noncomputable section
open P8Hardcore Real Finset Filter Classical MeasureTheory
variable {d : ℕ} {l : ℝ} {A : Type} [Fintype A]

/-- The lower pieces start at distance three. They carry unnormalized
weights, including every exterior restriction. -/
abbrev Ball (d : ℕ) (A : Type) [Fintype A] :=
  Fin d → Fin (d-1) → Fin (d-1) → Branch A

abbrev BallState (d : ℕ) (A : Type) :=
  Bool × (Fin d → Bool × (Fin (d-1) → Bool × (Fin (d-1) → A)))

def childBranch (l : ℝ) (hl : 0 ≤ l) (b : Ball d A) :=
  fun i => joinBranch l hl (fun j => joinBranch l hl (b i j))

def ballLaw (l : ℝ) (hl : 0 ≤ l) (b : Ball d A) (s : BallState d A) :=
  attach l (childBranch l hl b) s/attachZ l (childBranch l hl b)

def ballBit (i : Option (Fin d)) (s : BallState d A) : ℝ :=
  match i with
  | none => if s.1 then 1 else 0
  | some j => if (s.2 j).1 then 1 else 0

def ballStar (l : ℝ) (hl : 0 ≤ l) (b : Ball d A) :=
  attachedStar l hl (childBranch l hl b)

theorem ball_mean (hl : 0 ≤ l) (b : Ball d A) (i : Option (Fin d)) :
    (∑ s, ballLaw l hl b s*ballBit i s) = coord (ballStar l hl b) i := by
  unfold ballLaw
  simp only [div_mul_eq_mul_div,← sum_div]
  cases i with
  | none =>
    change _ = (joinBranch l hl (childBranch l hl b)).p
    unfold Branch.p
    apply congrArg (· / attachZ l (childBranch l hl b))
    apply sum_congr rfl
    intro s _
    simp only [ballBit,mul_ite,mul_one,mul_zero]
    rfl
  | some i =>
    change _ = attachedChild l (childBranch l hl b) i
    unfold attachedChild
    apply congrArg (· / attachZ l (childBranch l hl b))
    apply sum_congr rfl
    intro s _
    simp only [ballBit,mul_ite,mul_one,mul_zero]
    rfl

theorem ball_probability (hl : 0 ≤ l) (b : Ball d A) :
    IsProbability (ballLaw l hl b) := by
  constructor
  · intro s
    exact div_nonneg ((joinBranch l hl (childBranch l hl b)).nonneg s)
      (attach_pos hl _).le
  · unfold ballLaw
    rw [← sum_div]
    exact div_self (attach_pos hl _).ne'

variable {Ω : Type} {m : MeasurableSpace Ω} [MeasurableSpace Ω] {ν : Measure Ω}

/-- DLR test identity against bounded exterior functions. -/
structure BallDLR (ν : Measure Ω) (m : MeasurableSpace Ω)
    (l : ℝ) (hl : 0 ≤ l) (b : Ω → Ball d A) (obs : Ω → BallState d A) : Prop where
  measurable : ∀ s, Measurable[m] (fun ω => ballLaw l hl (b ω) s)
  test : ∀ (F : BallState d A → ℝ) (g : Ω → ℝ),
    Measurable[m] g → (∀ ω, 0 ≤ g ω ∧ g ω ≤ 1) →
    (∫ ω, (∑ s, ballLaw l hl (b ω) s*F s)*g ω ∂ν) =
      ∫ ω, F (obs ω)*g ω ∂ν

variable {hl : 0 ≤ l} {b : Ω → Ball d A}
  {obs : Ω → BallState d A}

theorem BallDLR.adapted (h : BallDLR ν m l hl b obs) (i : Option (Fin d)) :
    Measurable[m] (fun ω => coord (ballStar l hl (b ω)) i) := by
  have hs := h.measurable
  letI := m
  simp_rw [← ball_mean]
  exact Finset.measurable_sum univ (fun s _ => (hs s).mul measurable_const)

theorem BallDLR.conditional (h : BallDLR ν m l hl b obs) (i : Option (Fin d))
    (g : Ω → ℝ) (hg : Measurable[m] g) (hg' : ∀ ω, 0 ≤ g ω ∧ g ω ≤ 1) :
    (∫ ω, coord (ballStar l hl (b ω)) i*g ω ∂ν) =
      ∫ ω, ballBit i (obs ω)*g ω ∂ν := by
  simpa only [ball_mean] using h.test (ballBit i) g hg hg'

theorem ball_range (hl : 0 ≤ l) (b : Ball d A) (i : Option (Fin d)) :
    0 ≤ coord (ballStar l hl b) i ∧ coord (ballStar l hl b) i ≤ 1 := by
  rw [← ball_mean]
  have hh := ball_probability hl b
  have he (s : BallState d A) : 0 ≤ ballBit i s ∧ ballBit i s ≤ 1 := by
    cases i <;> simp only [ballBit] <;> split <;> norm_num
  exact ⟨sum_nonneg (fun s _ => mul_nonneg (hh.1 s) (he s).1),
    (sum_le_sum (fun s _ => mul_le_of_le_one_right (hh.1 s) (he s).2)).trans_eq hh.2⟩

end
end Transition.Band
#print axioms Transition.Band.BallDLR.conditional
#print axioms Transition.Band.ball_probability
