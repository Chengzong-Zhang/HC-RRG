import Transition.GeometryVacancyFineHitRisk
namespace Transition.Field.Fine.Hit
noncomputable section
open Real Finset Classical Filter Vacancy P8Hardcore
variable {n d : ℕ} {C : Type} [Fintype C]
variable {M A v δ : ℝ} {G : SimpleGraph (Fin n)} {H Y : Finset (Fin n)}

variable {w : Fin n → ℝ}

variable {a b c q y : ℝ}

theorem scalar (r : Large d) (hc : 0 ≤ c) (hc' : c ≤ n) (hc'' : n-c ≤ n*err d)
    (hy : 0 ≤ y) (hb : b ≤ 3*L d) (hby : n*b-n*err d ≤ c*(d*y))
    (hq : 0 ≤ q) (hq' : q ≤ 1)
    (h₁ : (1-2*err d)*exp (-a) ≤ q^d) (h₂ : q^d ≤ (1+4*err d)*exp (-a))
    (he : err d*exp (-a) ≤ power d (-1.3)) :
    n*(exp (-a)-power d (-1.244)) ≤ c*q^d ∧
    c*q^d ≤ n*(exp (-a)+power d (-1.244)) ∧
    n*(b*exp (-a)-power d (-1.244)) ≤ c*(d*y*q^(d-1)) := by
  have hp := Nat.cast_nonneg (α:=ℝ) n
  have h₀ := exp_nonneg (-a)
  have h₃ : 100*L d*(err d*exp (-a)) ≤ power d (-1.244) :=
    (mul_le_mul_of_nonneg_left he (by linarith [r.hl])).trans (pay r).1
  have h₄ : 4*(err d*exp (-a)) ≤ power d (-1.244) :=
    (mul_le_mul_of_nonneg_right (by linarith [r.hl]) (mul_nonneg r.small.1.le h₀)).trans h₃
  have h₅ := mul_le_mul_of_nonneg_left h₄ hp
  refine ⟨?_,?_,?_⟩
  · linarith only [h₅,mul_le_mul_of_nonneg_left h₁ hc,mul_le_mul_of_nonneg_right hc'' h₀,
      mul_le_mul_of_nonneg_right hc' (mul_nonneg r.small.1.le h₀),
      mul_nonneg hp (mul_nonneg r.small.1.le h₀)]
  · linarith only [h₅,mul_le_mul_of_nonneg_left h₂ hp,
      mul_le_mul_of_nonneg_right hc' (pow_nonneg hq d)]
  rw [← mul_assoc]
  have h₆ : q^d ≤ q^(d-1) := pow_le_pow_of_le_one hq hq' (Nat.sub_le _ _)
  refine le_trans ?_ (mul_le_mul hby (h₁.trans h₆)
    (mul_nonneg (by linarith [r.small.2]) h₀) (by positivity))
  have h₇ : 1+2*b ≤ 100*L d := by linarith [r.hl]
  linarith only [mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_right h₇
    (mul_nonneg r.small.1.le h₀)).trans h₃) hp,
    mul_nonneg hp (mul_nonneg (sq_nonneg (err d)) h₀)]

end
end Transition.Field.Fine.Hit
#print axioms Transition.Field.Fine.Hit.scalar
