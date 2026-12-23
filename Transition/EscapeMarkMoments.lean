import Transition.GeometryVacancyMoments

namespace Transition.EscapeMarks
noncomputable section
open Classical Finset Vacancy

variable {C : Type} [Fintype C] {d : ℕ}

def markSum (f : C → ℝ) (g : Fin d → C) : ℝ := ∑ i, f (g i)

def markTilt (p a : C → ℝ) (c : C) : ℝ := p c*a c / Vacancy.expectation p a

theorem markTilt_probability (p a : C → ℝ) (hp : ∀ c, 0 ≤ p c) (ha : ∀ c, 0 ≤ a c)
    (h : 0 < Vacancy.expectation p a) : P8Hardcore.IsProbability (markTilt p a) := by
  refine ⟨fun c => div_nonneg (mul_nonneg (hp c) (ha c)) h.le,?_⟩
  unfold markTilt
  rw [← sum_div]
  exact div_self h.ne'

/-- Weighting a product of slot colors by a product of per-slot factors
is exactly the product of the tilted one-slot color distributions. -/
theorem markTilt_expectation (p a : C → ℝ) (h : Vacancy.expectation p a ≠ 0)
    (T : (Fin d → C) → ℝ) :
    Vacancy.expectation (C := Fin d → C) (colorWeight p) (fun g => Vacancy.vacancy a g * T g) =
      (Vacancy.expectation p a)^d * Vacancy.expectation (C := Fin d → C)
        (colorWeight (markTilt p a)) T := by
  have hprod (g : Fin d → C) :
      (Vacancy.expectation p a)^d * colorWeight (markTilt p a) g =
        colorWeight p g * Vacancy.vacancy a g := by
    unfold colorWeight Vacancy.vacancy markTilt
    rw [prod_div_distrib,prod_const,card_univ,Fintype.card_fin,prod_mul_distrib,← mul_div_assoc,
      mul_div_cancel_left₀ _ (pow_ne_zero d h)]
  unfold Vacancy.expectation
  rw [mul_sum]
  refine sum_congr rfl fun g _ => ?_
  rw [← mul_assoc, ← mul_assoc]
  exact congrArg (· * T g) (hprod g).symm

theorem mark_weighted_mean (p a f : C → ℝ) :
    Vacancy.expectation (C := Fin d → C) (colorWeight p)
      (fun g => Vacancy.vacancy a g * markSum f g) =
      (d:ℝ) * Vacancy.expectation (C := C) p (fun c => a c*f c) *
        (Vacancy.expectation (C := C) p a)^(d-1) := by
  unfold Vacancy.expectation markSum
  simp only [mul_assoc, mul_sum]
  rw [sum_comm]
  have h (i : Fin d) :
      (∑ g : Fin d → C, colorWeight p g * (Vacancy.vacancy a g * f (g i))) =
        (∑ c, p c*(a c*f c)) * (∑ c, p c*a c)^(d-1) := by
    let w (j : Fin d) (c : C) : ℝ := p c*a c*(if j=i then f c else 1)
    have he (g : Fin d → C) :
        colorWeight p g * (Vacancy.vacancy a g * f (g i)) = ∏ j, w j (g j) := by
      unfold colorWeight Vacancy.vacancy w
      simp only [prod_mul_distrib]
      have h₁ : (∏ j : Fin d, if j=i then f (g j) else 1) = f (g i) := by simp
      rw [h₁,mul_assoc]
    rw [sum_congr rfl (fun g _ => he g),← Fintype.prod_sum w,
      ← prod_erase_mul _ _ (mem_univ i)]
    have hrest : (∏ j ∈ (univ : Finset (Fin d)).erase i, ∑ c, w j c) =
        (∑ c, p c*a c)^(d-1) := by
      have hc : ((univ : Finset (Fin d)).erase i).card = d-1 := by
        rw [card_erase_of_mem (mem_univ i),card_univ,Fintype.card_fin]
      rw [← hc,← prod_const]
      refine prod_congr rfl fun j hj => ?_
      simp [w,(mem_erase.mp hj).1]
    rw [hrest]
    simp only [w,if_true,mul_assoc]
    ring
  rw [sum_congr rfl (fun i _ => h i),sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  ring_nf
  rw [show (∑ c, (d:ℝ)*p c*a c*f c) = d * ∑ c, p c*a c*f c by
    rw [mul_sum]
    exact sum_congr rfl fun c _ => by ring]
  ring

theorem positive_mark_sum_lower (p a f : C → ℝ) (hp : ∀ c, 0 ≤ p c)
    (ha : ∀ c, 0 ≤ a c) (t : ℝ) :
    (d:ℝ) * Vacancy.expectation (C := C) p (fun c => a c*f c) *
        (Vacancy.expectation (C := C) p a)^(d-1) -
      t * (Vacancy.expectation (C := C) p a)^d ≤
      Vacancy.expectation (C := Fin d → C) (colorWeight p)
        (fun g => Vacancy.vacancy a g * max (markSum f g-t) 0) := by
  rw [← mark_weighted_mean (d:=d) p a f,← vacancy_mean (d:=d) p a]
  unfold Vacancy.expectation
  rw [mul_sum,← sum_sub_distrib]
  refine sum_le_sum fun g _ => ?_
  have hpa : 0 ≤ colorWeight p g * Vacancy.vacancy a g := mul_nonneg
    (prod_nonneg fun _ _ => hp _) (prod_nonneg fun _ _ => ha _)
  calc
    _ = (colorWeight p g * Vacancy.vacancy a g) * (markSum f g-t) := by ring
    _ ≤ (colorWeight p g * Vacancy.vacancy a g) * max (markSum f g-t) 0 :=
      mul_le_mul_of_nonneg_left (le_max_left _ _) hpa
    _ = _ := by ring

end
end Transition.EscapeMarks

#print axioms Transition.EscapeMarks.mark_weighted_mean
#print axioms Transition.EscapeMarks.positive_mark_sum_lower
#print axioms Transition.EscapeMarks.markTilt_expectation
