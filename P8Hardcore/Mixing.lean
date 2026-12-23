import P8Hardcore.Model
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

namespace P8Hardcore
noncomputable section
open Classical

variable {S : Type*} [Fintype S]

def normSq (μ f : S → ℝ) : ℝ := mean μ fun x => f x ^ 2

def IsProbability (q : S → ℝ) : Prop := (∀ x, 0 ≤ q x) ∧ ∑ x, q x = 1

def IsKernel (P : S → S → ℝ) : Prop :=
  (∀ x y, 0 ≤ P x y) ∧ ∀ x, ∑ y, P x y = 1

def IsReversible (μ : S → ℝ) (P : S → S → ℝ) : Prop :=
  ∀ x y, μ x * P x y = μ y * P y x

theorem inner_step_swap {μ : S → ℝ} {P : S → S → ℝ} (hrev : IsReversible μ P)
    (f g : S → ℝ) :
    mean μ (fun x => f x * step P g x) = mean μ (fun x => step P f x * g x) := by
  simp only [mean, step, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro y _
  apply Finset.sum_congr rfl
  intro x _
  calc
    _ = (μ x * P x y) * (f x * g y) := by ring
    _ = _ := by rw [hrev x y]; ring

theorem variance_pos_of_ne {μ : S → ℝ} (hμ : ∀ x, 0 < μ x) (f : S → ℝ)
    {x y : S} (h : f x ≠ f y) : 0 < variance μ f := by
  let a := mean μ f
  have bound (z : S) : μ z * (f z - a)^2 ≤ variance μ f :=
    Finset.single_le_sum (f := fun w => μ w * (f w - a)^2)
      (fun w _ => mul_nonneg (hμ w).le (sq_nonneg _)) (Finset.mem_univ z)
  by_cases hx : f x = a
  · exact (mul_pos (hμ y) (sq_pos_of_ne_zero (sub_ne_zero.mpr (by
      intro hy
      exact h (hx.trans hy.symm))))).trans_le (bound y)
  · exact (mul_pos (hμ x) (sq_pos_of_ne_zero (sub_ne_zero.mpr hx))).trans_le (bound x)

theorem gap_of_poincare {μ : S → ℝ} {P : S → S → ℝ} {γ : ℝ}
    (hvar : ∃ f, 0 < variance μ f)
    (h : ∀ f, γ * variance μ f ≤ dirichlet μ P f) :
    γ ≤ spectralGap μ P := by
  obtain ⟨f, hf⟩ := hvar
  unfold spectralGap
  refine le_csInf ⟨_, f, hf, rfl⟩ ?_
  rintro r ⟨g, hg, rfl⟩
  exact (le_div_iff₀ hg).2 (h g)

theorem tv_le_of_density {μ : S → ℝ} (hμ : IsProbability μ) (f : S → ℝ) :
    totalVariation (fun x => μ x * (1 + f x)) μ ≤ Real.sqrt (normSq μ f) / 2 := by
  have hs (x : S) : Real.sqrt (μ x) ^ 2 = μ x := Real.sq_sqrt (hμ.1 x)
  have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun x => Real.sqrt (μ x))
    (fun x => Real.sqrt (μ x) * |f x|)
  simp only [← mul_assoc, ← pow_two, mul_pow, hs, sq_abs, hμ.2, one_mul] at h
  unfold totalVariation normSq mean
  simp only [show ∀ x, μ x * (1 + f x) - μ x = μ x * f x by intro; ring,
    abs_mul, abs_of_nonneg (hμ.1 _)]
  apply div_le_div_of_nonneg_right _ (by norm_num)
  exact Real.le_sqrt_of_sq_le h

theorem mean_step {μ : S → ℝ} {P : S → S → ℝ}
    (hP : IsKernel P) (hrev : IsReversible μ P) (f : S → ℝ) :
    mean μ (step P f) = mean μ f := by
  unfold mean step
  simp only [Finset.mul_sum, ← mul_assoc]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro y _
  calc
    _ = ∑ x, P y x * (μ y * f y) := by
      apply Finset.sum_congr rfl
      intro x _
      rw [hrev x y]
      ring
    _ = _ := by rw [← Finset.sum_mul, hP.2, one_mul]

theorem evolve_density {μ : S → ℝ} {P : S → S → ℝ}
    (hP : IsKernel P) (hrev : IsReversible μ P) (f : S → ℝ) :
    evolve P (fun x => μ x * (1 + f x)) = fun y => μ y * (1 + step P f y) := by
  ext y
  unfold evolve step
  calc
    _ = ∑ x, μ y * (P y x * (1 + f x)) := by
      apply Finset.sum_congr rfl
      intro x _
      rw [show μ x * (1 + f x) * P x y = (μ x * P x y) * (1 + f x) by ring,
        hrev x y, mul_assoc]
    _ = _ := by
      simp only [← Finset.mul_sum, mul_add, mul_one, Finset.sum_add_distrib, hP.2]

theorem iterate_density {μ : S → ℝ} {P : S → S → ℝ}
    (hP : IsKernel P) (hrev : IsReversible μ P) (f : S → ℝ) (t : ℕ) :
    (evolve P)^[t] (fun x => μ x * (1 + f x)) =
      fun y => μ y * (1 + (step P)^[t] f y) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [Function.iterate_succ_apply', ih, evolve_density hP hrev, Function.iterate_succ_apply']

theorem normSq_step_iterate {μ : S → ℝ} {P : S → S → ℝ} {r : ℝ}
    (hP : IsKernel P) (hrev : IsReversible μ P) (hr : 0 ≤ r)
    (hcontract : ∀ f, mean μ f = 0 → normSq μ (step P f) ≤ r * normSq μ f)
    (f : S → ℝ) (hf : mean μ f = 0) (t : ℕ) :
    normSq μ ((step P)^[t] f) ≤ r ^ t * normSq μ f := by
  have hmean (s : ℕ) : mean μ ((step P)^[s] f) = 0 := by
    induction s with
    | zero => exact hf
    | succ s ih => rwa [Function.iterate_succ_apply', mean_step hP hrev]
  induction t with
  | zero => simp
  | succ t ih =>
    rw [Function.iterate_succ_apply', pow_succ']
    rw [mul_assoc]
    exact (hcontract _ (hmean t)).trans (mul_le_mul_of_nonneg_left ih hr)

/-- An L² warm start and a discrete Poincaré inequality yield TV decay.
The operator inequality holds, for example, for an average of orthogonal
projections. The rate is sufficient for the mixing-time bounds. -/
theorem tv_iterate_of_poincare {μ : S → ℝ} {P : S → S → ℝ} {γ : ℝ}
    (hμ : IsProbability μ) (hP : IsKernel P) (hrev : IsReversible μ P)
    (hγ : γ ≤ 1)
    (hoperator : ∀ f, normSq μ (step P f) ≤ mean μ (fun x => f x * step P f x))
    (hpoincare : ∀ f, γ * variance μ f ≤ dirichlet μ P f)
    (f : S → ℝ) (hf : mean μ f = 0) (t : ℕ) :
    totalVariation ((evolve P)^[t] (fun x => μ x * (1 + f x))) μ ≤
      Real.sqrt ((1 - γ) ^ t * normSq μ f) / 2 := by
  have hc (g : S → ℝ) (hg : mean μ g = 0) :
      normSq μ (step P g) ≤ (1 - γ) * normSq μ g := by
    have hv : variance μ g = normSq μ g := by simp [variance, normSq, hg]
    have he : dirichlet μ P g = normSq μ g - mean μ (fun x => g x * step P g x) := by
      simp [dirichlet, normSq, mean, mul_sub, ← Finset.sum_sub_distrib, pow_two]
    have h := hpoincare g
    rw [hv, he] at h
    linarith [hoperator g]
  rw [iterate_density hP hrev]
  refine (tv_le_of_density hμ _).trans (div_le_div_of_nonneg_right ?_ (by norm_num))
  exact Real.sqrt_le_sqrt (normSq_step_iterate hP hrev (sub_nonneg.mpr hγ) hc f hf t)

theorem probability_pointMass (x : S) : IsProbability (pointMass x) := by
  constructor
  · intro y
    unfold pointMass
    split <;> norm_num
  · simp [pointMass, eq_comm]

/-- The squared centered density of an A-warm probability law is at most A-1. -/
theorem warm_density {μ q : S → ℝ} {A : ℝ} (hμ : IsProbability μ) (hq : IsProbability q)
    (hp : ∀ x, 0 < μ x) (hdom : ∀ x, q x ≤ A * μ x) :
    ∃ f, (∀ x, q x = μ x * (1 + f x)) ∧ mean μ f = 0 ∧ normSq μ f ≤ A - 1 := by
  let f : S → ℝ := fun x => q x / μ x - 1
  have hval (x : S) : q x = μ x * (1 + f x) := by
    dsimp [f]
    field_simp [(hp x).ne']
  have hmean : mean μ f = 0 := by
    unfold mean
    calc
      _ = ∑ x, (q x - μ x) := by
        apply Finset.sum_congr rfl
        intro x _
        linarith only [hval x]
      _ = _ := by rw [Finset.sum_sub_distrib, hq.2, hμ.2, sub_self]
  refine ⟨f, hval, hmean, ?_⟩
  calc
    _ ≤ ∑ x, ((A - 2) * q x + μ x) := by
      apply Finset.sum_le_sum
      intro x _
      have hb : q x / μ x ≤ A := (div_le_iff₀ (hp x)).2 (hdom x)
      have he : 0 ≤ 1 + f x := by
        rw [show 1 + f x = q x / μ x by dsimp [f]; ring]
        exact div_nonneg (hq.1 x) (hp x).le
      have hm := mul_le_mul_of_nonneg_right (show 1 + f x ≤ A by dsimp [f]; linarith) he
      have hm' := mul_le_mul_of_nonneg_left hm (hp x).le
      change μ x * f x ^ 2 ≤ _
      rw [hval x]
      calc
        _ = μ x * ((1 + f x) * (1 + f x)) - 2 * (μ x * (1 + f x)) + μ x := by ring
        _ ≤ μ x * (A * (1 + f x)) - 2 * (μ x * (1 + f x)) + μ x :=
          add_le_add_right (sub_le_sub_right hm' _) _
        _ = _ := by ring
    _ = _ := by rw [Finset.sum_add_distrib, ← Finset.mul_sum, hq.2, hμ.2]; ring

theorem tv_triangle (p q r : S → ℝ) :
    totalVariation p r ≤ totalVariation p q + totalVariation q r := by
  unfold totalVariation
  rw [← add_div, ← Finset.sum_add_distrib]
  exact div_le_div_of_nonneg_right (Finset.sum_le_sum fun x _ => by
    rw [show p x - r x = (p x - q x) + (q x - r x) by ring]
    exact abs_add_le _ _) (by norm_num)

theorem tv_evolve_le {P : S → S → ℝ} (hP : IsKernel P) (p q : S → ℝ) :
    totalVariation (evolve P p) (evolve P q) ≤ totalVariation p q := by
  unfold totalVariation
  apply div_le_div_of_nonneg_right _ (by norm_num)
  calc
    _ ≤ ∑ y, ∑ x, |p x - q x| * P x y := by
      apply Finset.sum_le_sum
      intro y _
      simp only [evolve, ← Finset.sum_sub_distrib, ← sub_mul, ← abs_mul,
        abs_of_nonneg (hP.1 _ y)]
      simpa only [abs_mul, abs_of_nonneg (hP.1 _ y)] using
        (Finset.abs_sum_le_sum_abs (fun x => (p x - q x) * P x y) Finset.univ)
    _ = _ := by rw [Finset.sum_comm]; simp [← Finset.mul_sum, hP.2]

theorem tv_iterate_le {P : S → S → ℝ} (hP : IsKernel P) (p q : S → ℝ) (t : ℕ) :
    totalVariation ((evolve P)^[t] p) ((evolve P)^[t] q) ≤ totalVariation p q := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    exact (tv_evolve_le hP _ _).trans ih

theorem evolve_probability {P : S → S → ℝ} (hP : IsKernel P) {q : S → ℝ}
    (hq : IsProbability q) : IsProbability (evolve P q) := by
  constructor
  · exact fun y => Finset.sum_nonneg fun x _ => mul_nonneg (hq.1 x) (hP.1 x y)
  · unfold evolve
    rw [Finset.sum_comm]
    simp [← Finset.mul_sum, hP.2, hq.2]

theorem mean_evolve (P : S → S → ℝ) (q f : S → ℝ) :
    mean (evolve P q) f = mean q (step P f) := by
  simp only [mean, evolve, step, Finset.sum_mul, Finset.mul_sum, mul_assoc]
  rw [Finset.sum_comm]

theorem tv_pointMass (q : S → ℝ) (hq : IsProbability q) (x : S) :
    totalVariation q (pointMass x) = 1 - q x := by
  have hx : q x ≤ 1 := hq.2 ▸
    Finset.single_le_sum (f := q) (fun y _ => hq.1 y) (Finset.mem_univ x)
  have hs : ∑ y ∈ Finset.univ.erase x, q y = 1 - q x :=
    eq_sub_of_add_eq (by rw [Finset.sum_erase_add _ _ (Finset.mem_univ _), hq.2])
  unfold totalVariation
  rw [← Finset.sum_erase_add Finset.univ _ (Finset.mem_univ x)]
  have hsum : ∑ y ∈ Finset.univ.erase x, |q y - pointMass x y| =
      ∑ y ∈ Finset.univ.erase x, q y := by
    apply Finset.sum_congr rfl
    intro y hy
    simp [pointMass, Ne.symm (Finset.ne_of_mem_erase hy), abs_of_nonneg (hq.1 y)]
  rw [hsum, hs]
  simp [pointMass, abs_of_nonpos (sub_nonpos.mpr hx)]

end
end P8Hardcore
