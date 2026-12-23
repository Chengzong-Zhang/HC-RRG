import Transition.Clock

namespace Transition.Empirical
open P8Hardcore Finset
noncomputable section
open Classical

variable {V Ω : Type*} [Fintype V] [Fintype Ω]
variable (K : V → Ω → Ω → ℝ) (ψ : V → Ω → ℝ)

def residual (i : V) (x : Ω) : ℝ :=
  ψ i x - step (K i) (ψ i) x

def averageResidual (x : Ω) : ℝ :=
  (∑ i, residual K ψ i x) / Fintype.card V

/-- Exact resampling identity used to pass from bounded tilted energy to
the empirical single-site Gibbs equations. -/
theorem tilt_residual_identity (μ F : Ω → ℝ)
    (hk : ∀ i, IsKernel (K i)) (hr : ∀ i, IsReversible μ (K i))
    (hid : ∀ i x, step (K i) (step (K i) (ψ i)) x = step (K i) (ψ i) x) :
    mean μ (fun x => F x^2 * (averageResidual K ψ x)^2) =
      (∑ i, ∑ x, ∑ y, (μ x * K i x y) * residual K ψ i x *
        (F x^2 * averageResidual K ψ x - F y^2 * averageResidual K ψ y)) /
        Fintype.card V := by
  let a := residual K ψ
  let A := averageResidual K ψ
  let Q := fun x => F x^2 * A x
  have hzero (i : V) (x : Ω) : ∑ y, K i x y * a i y = 0 := by
    simp only [a,residual,mul_sub,sum_sub_distrib]
    change step (K i) (ψ i) x - step (K i) (step (K i) (ψ i)) x = 0
    rw [hid,sub_self]
  have h₁ (i : V) : (∑ x, ∑ y, (μ x * K i x y) * a i x * Q x) =
      ∑ x, μ x * a i x * Q x := by
    apply sum_congr rfl
    intro x _
    calc
      _ = ∑ y, K i x y * (μ x * a i x * Q x) := by
        apply sum_congr rfl
        intro y _
        ring
      _ = _ := by rw [← sum_mul,(hk i).2 x,one_mul]
  have h₂ (i : V) : (∑ x, ∑ y, (μ x * K i x y) * a i x * Q y) = 0 := by
    rw [sum_comm]
    apply sum_eq_zero
    intro y _
    calc
      _ = ∑ x, (K i y x * a i x) * (μ y * Q y) := by
        apply sum_congr rfl
        intro x _
        rw [hr i x y]
        ring
      _ = 0 := by rw [← sum_mul,hzero,zero_mul]
  change mean μ (fun x => F x^2 * (A x)^2) =
    (∑ i, ∑ x, ∑ y, (μ x * K i x y) * a i x * (Q x - Q y)) / Fintype.card V
  calc
    _ = ∑ x, (∑ i, μ x * a i x * Q x) / Fintype.card V := by
      unfold mean
      apply sum_congr rfl
      intro x _
      have hsum : (∑ i, μ x * a i x * Q x) = μ x * Q x * ∑ i, a i x := by
        rw [mul_sum]
        exact sum_congr rfl fun _ _ => by ring
      rw [hsum]
      change μ x * (F x^2 * A x^2) = μ x * (F x^2 * A x) *
        (∑ i, a i x) / Fintype.card V
      rw [mul_div_assoc]
      change μ x * (F x^2 * A x^2) = μ x * (F x^2 * A x) * A x
      ring
    _ = _ := by
      rw [← sum_div,sum_comm]
      apply congrArg (· / (Fintype.card V : ℝ))
      apply sum_congr rfl
      intro i _
      simp only [mul_sub,sum_sub_distrib,h₁,h₂,sub_zero]

def resamplingEnergy (μ F : Ω → ℝ) : ℝ :=
  ∑ i, ∑ x, ∑ y, (μ x * K i x y) * (F x-F y)^2

private theorem square_difference_bound (x y : ℝ) {t : ℝ} (ht : 0 < t) :
    |x^2-y^2| ≤ (x-y)^2/t + t*(x^2+y^2) := by
  rw [show x^2-y^2 = (x-y)*(x+y) by ring,abs_mul]
  have h := sq_nonneg (|x-y|-t*|x+y|)
  rw [sub_sq, sq_abs, mul_pow, sq_abs] at h
  have he := mul_le_mul_of_nonneg_left (sq_nonneg (x-y)) (sq_nonneg t)
  have hs := sq_nonneg (x-y)
  calc
    _ ≤ ((x-y)^2+t^2*(x+y)^2)/(2*t) := (le_div_iff₀ (by positivity)).mpr
      (by nlinarith only [h])
    _ ≤ (x-y)^2/t + t*(x^2+y^2) := by
      apply (div_le_iff₀ (by positivity : 0 < 2*t)).mpr
      rw [show ((x-y)^2/t+t*(x^2+y^2))*(2*t) =
        2*(x-y)^2+2*t^2*(x^2+y^2) by field_simp <;> ring]
      nlinarith only [he,hs]

private theorem source_sum (μ : Ω → ℝ) (hk : ∀ i, IsKernel (K i)) (f : Ω → ℝ) :
    (∑ i, ∑ x, ∑ y, (μ x * K i x y) * f x) = (Fintype.card V : ℝ) * mean μ f := by
  unfold mean
  have hx (i : V) (x : Ω) : (∑ y, (μ x * K i x y) * f x) = μ x * f x := by
    rw [show (∑ y, (μ x * K i x y) * f x) = ∑ y, K i x y * (μ x * f x) by
      exact sum_congr rfl fun _ _ => by ring]
    rw [← sum_mul,(hk i).2,one_mul]
  simp [hx]

/-- Quantitative tilted residual estimate. If total resampling energy stays
bounded, local changes of the residual average have order 1/n and the density
has unit square mean, taking t = n^(-1/2) gives the two needed error rates. -/
theorem tilt_residual_bound [Nonempty V] (μ F : Ω → ℝ)
    (hμ : ∀ x, 0 ≤ μ x) (hk : ∀ i, IsKernel (K i)) (hr : ∀ i, IsReversible μ (K i))
    (hid : ∀ i x, step (K i) (step (K i) (ψ i)) x = step (K i) (ψ i) x)
    {B M D t : ℝ} (hB : 0 ≤ B) (hM : 0 ≤ M) (ht : 0 < t)
    (ha : ∀ i x, |residual K ψ i x| ≤ B) (hA : ∀ x, |averageResidual K ψ x| ≤ M)
    (hchange : ∀ i x y, 0 < K i x y →
      |averageResidual K ψ x-averageResidual K ψ y| ≤ D) :
    mean μ (fun x => F x^2 * (averageResidual K ψ x)^2) ≤
      (B*M/t) * resamplingEnergy K μ F / Fintype.card V +
        (2*B*M*t+B*D)*normSq μ F := by
  let A := averageResidual K ψ
  have hn : 0 < (Fintype.card V : ℝ) := by exact_mod_cast Fintype.card_pos
  have hsrc := source_sum K μ hk (fun x => F x^2)
  have hdst : (∑ i, ∑ x, ∑ y, (μ x * K i x y) * F y^2) =
      (Fintype.card V : ℝ) * normSq μ F := by
    calc
      _ = ∑ i, ∑ x, ∑ y, (μ x * K i x y) * F x^2 := by
        apply sum_congr rfl
        intro i _
        rw [sum_comm]
        apply sum_congr rfl
        intro x _
        exact sum_congr rfl fun y _ => by rw [hr i y x]
      _ = _ := hsrc
  rw [tilt_residual_identity K ψ μ F hk hr hid]
  apply (div_le_iff₀ hn).mpr
  rw [add_mul,div_mul_cancel₀ _ hn.ne',mul_assoc,
    mul_comm (normSq μ F) (Fintype.card V : ℝ)]
  calc
    _ ≤ ∑ i, ∑ x, ∑ y, (μ x * K i x y) *
        ((B*M/t)*(F x-F y)^2+(B*M*t)*F x^2+(B*M*t+B*D)*F y^2) := by
      refine sum_le_sum (fun i _ => sum_le_sum (fun x _ => sum_le_sum (fun y _ => ?_)))
      rcases ((hk i).1 x y).eq_or_lt with h0|hpos
      · simp [← h0]
      have habs : |F x^2*A x-F y^2*A y| ≤ M*|F x^2-F y^2| + D*F y^2 := by
        rw [show F x^2*A x-F y^2*A y = A x*(F x^2-F y^2)+(A x-A y)*F y^2 by ring]
        refine (abs_add_le _ _).trans ?_
        simp only [abs_mul,abs_pow,sq_abs]
        exact add_le_add (mul_le_mul_of_nonneg_right (hA x) (abs_nonneg _))
          (mul_le_mul_of_nonneg_right (hchange i x y hpos) (sq_nonneg _))
      rw [mul_assoc]
      apply mul_le_mul_of_nonneg_left _ (mul_nonneg (hμ x) hpos.le)
      refine (le_abs_self _).trans ?_
      rw [abs_mul]
      refine (mul_le_mul (ha i x) habs (abs_nonneg _) hB).trans ?_
      have h := mul_le_mul_of_nonneg_left (square_difference_bound (F x) (F y) ht)
        (mul_nonneg hB hM)
      linarith only [h, show B * (M * |F x^2-F y^2| + D * F y^2) =
        B*M*|F x^2-F y^2|+B*D*F y^2 by ring,
        show B*M*((F x-F y)^2/t+t*(F x^2+F y^2)) =
          (B*M/t)*(F x-F y)^2+B*M*t*(F x^2+F y^2) by ring]
    _ = (B*M/t)*resamplingEnergy K μ F +
        (2*B*M*t+B*D)*((Fintype.card V : ℝ)*normSq μ F) := by
      calc
        _ = (B*M/t)*resamplingEnergy K μ F +
              (B*M*t)*(∑ i, ∑ x, ∑ y, μ x * K i x y * F x^2) +
              (B*M*t+B*D)*(∑ i, ∑ x, ∑ y, μ x * K i x y * F y^2) := by
          simp only [resamplingEnergy,mul_sum,mul_add,← sum_add_distrib]
          apply sum_congr rfl
          intro i _
          apply sum_congr rfl
          intro x _
          exact sum_congr rfl fun y _ => by ring
        _ = _ := by rw [hsrc,hdst]; simp only [normSq]; ring
private theorem site_resampling_energy (μ f : Ω → ℝ) (P : Ω → Ω → ℝ)
    (hk : IsKernel P) (hr : IsReversible μ P) :
    (∑ x, ∑ y, μ x * P x y * (f x-f y)^2) = 2*dirichlet μ P f := by
  have h₁ : (∑ x, ∑ y, μ x * P x y * f x^2) = normSq μ f := by
    unfold normSq mean
    apply sum_congr rfl
    intro x _
    rw [show (∑ y, μ x * P x y * f x^2) = ∑ y, P x y * (μ x * f x^2) by
      exact sum_congr rfl fun _ _ => by ring]
    rw [← sum_mul,hk.2,one_mul]
  have h₂ : (∑ x, ∑ y, μ x * P x y * f y^2) = normSq μ f := by
    rw [sum_comm,← h₁]
    exact sum_congr rfl fun x _ => sum_congr rfl fun y _ => by rw [hr y x]
  have h₃ : (∑ x, ∑ y, μ x * P x y * (f x * f y)) =
      mean μ (fun x => f x * step P f x) := by
    unfold mean step
    simp only [mul_sum]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
  calc
    _ = (∑ x, ∑ y, μ x * P x y * f x^2) +
        (∑ x, ∑ y, μ x * P x y * f y^2) -
        2*(∑ x, ∑ y, μ x * P x y * (f x * f y)) := by
      simp only [mul_sum,← sum_add_distrib,← sum_sub_distrib]
      exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
    _ = _ := by
      rw [h₁,h₂,h₃]
      unfold dirichlet normSq mean
      simp only [mul_sub,sum_sub_distrib,pow_two]
      ring

section
variable [Nonempty V] (G : SimpleGraph V) (z : ℝ) (F : State G → ℝ)

theorem hardCore_resampling_energy (hz : 0 < z) :
    resamplingEnergy (siteKernel G (fun _ => z)) (hardCore G (fun _ => z)) F =
      2*birthEnergy G (fun _ => z) F / (1+z) := by
  let μ := hardCore G (fun _ => z)
  let P := siteKernel G (fun _ => z)
  unfold resamplingEnergy
  have he (i : V) := site_resampling_energy μ F (P i)
    ⟨siteKernel_nonneg G _ (fun _ => hz) i,siteKernel_sum G _ (fun _ => hz) i⟩
    (siteKernel_balance G _ i)
  change (∑ i, ∑ x, ∑ y, μ x * P i x y * (F x-F y)^2) = _
  rw [sum_congr rfl (fun i _ => he i), ← mul_sum]
  have hdir (i : V) : dirichlet μ (P i) F =
      (∑ X, μ X * if h : Available G X i then
          z * (F (insertState G X i h)-F X)^2 else 0) / (1+z) := by
    simpa only [μ,P,dirichlet,pow_two] using
      site_birth_bilinear G (fun _ => z) (fun _ => hz) i F F
  rw [sum_congr rfl (fun i _ => hdir i),← sum_div,sum_comm,mul_div_assoc]
  congr 1
  simp only [birthEnergy, μ, mul_sum]

end

end
end Transition.Empirical

#print axioms Transition.Empirical.tilt_residual_identity
#print axioms Transition.Empirical.tilt_residual_bound
#print axioms Transition.Empirical.hardCore_resampling_energy
