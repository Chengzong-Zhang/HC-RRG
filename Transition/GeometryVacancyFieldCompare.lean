import Transition.GeometryVacancyFieldEntropy
namespace Transition.Field
noncomputable section
open Real Finset Classical
variable {I : Type} [Fintype I] [Nonempty I]

/-- The comparison vector has exactly the total mass of m. -/
def comparison (r m : I → ℝ) (i : I) := ((∑ j, m j)/(∑ j, r j))*r i

theorem comparison_sum (r m : I → ℝ) (hr : ∀ i, 0 < r i) :
    ∑ i, comparison r m i = ∑ i, m i := by
  unfold comparison
  rw [← mul_sum,div_mul_cancel₀ _ (sum_pos (fun j _ => hr j) univ_nonempty).ne']

theorem comparison_pos (r m : I → ℝ) (hr : ∀ i, 0 < r i) (hm : ∀ i, 0 < m i) (i : I) :
    0 < comparison r m i :=
  mul_pos (div_pos (sum_pos (fun j _ => hm j) univ_nonempty)
    (sum_pos (fun j _ => hr j) univ_nonempty)) (hr i)

theorem comparison_log (r m : I → ℝ) (hr : ∀ i, 0 < r i) (hm : ∀ i, 0 < m i)
    {l : ℝ} (hl : 0 < l) (i : I) :
    log (comparison r m i/m i) = log (l*r i/m i)-log (l*(∑ j, r j)/(∑ j, m j)) := by
  have h₁ : 0 < ∑ j, m j := sum_pos (fun j _ => hm j) univ_nonempty
  have h₂ : 0 < ∑ j, r j := sum_pos (fun j _ => hr j) univ_nonempty
  have hi := hm i
  have hj := hr i
  unfold comparison
  rw [log_div (by positivity) hi.ne',log_mul (div_pos h₁ h₂).ne' hj.ne',
    log_div h₁.ne' h₂.ne',log_div (mul_pos hl hj).ne' hi.ne', log_mul hl.ne' hj.ne',
    log_div (mul_pos hl h₂).ne' h₁.ne',log_mul hl.ne' h₂.ne']
  ring

theorem comparison_jensen (r m : I → ℝ) (hr : ∀ i, 0 < r i) (hm : ∀ i, 0 < m i)
    {l : ℝ} (hl : 0 < l) :
    let g := fun i => log (l*r i/m i)
    let J := log (l*(∑ j, r j)/(∑ j, m j))
    (∑ i, m i*g i) ≤ (∑ i, m i)*J ∧
    (∑ i, m i)*J ≤ ∑ i, comparison r m i*g i ∧
    (∑ i, |comparison r m i-m i|)^2 ≤
      (∑ i, m i)*((∑ i, comparison r m i*g i)-(∑ i, m i*g i)) := by
  intro g J
  have hp := comparison_pos r m hr hm
  have hs := comparison_sum r m hr
  have h := weighted_jensen (comparison r m) m hp hm hs
  have h' := weighted_l1 (comparison r m) m hp hm hs
  have he (i) : log (comparison r m i/m i) = g i-J := comparison_log r m hr hm hl i
  simp only [he,mul_sub,sum_sub_distrib,← sum_mul,hs] at h
  simp only [he,sub_mul,mul_sub,sum_sub_distrib,← sum_mul,hs] at h'
  rw [sub_self,sub_zero,← mul_sub] at h'
  exact ⟨sub_nonpos.mp h.1,sub_nonneg.mp h.2,h'⟩

theorem comparison_scaled (r m : I → ℝ) (hr : ∀ i, 0 < r i) (hm : ∀ i, 0 < m i)
    {l ρ : ℝ} (hl : 0 < l) (hρ : 0 < ρ) :
    let g := fun i => log (l*r i/m i)
    let M := ρ*(∑ i, m i)
    let R := ρ*(∑ i, r i)
    let J := log (l*R/M)
    ρ*(∑ i, m i*g i) ≤ M*J ∧
    M*J ≤ ρ*(∑ i, comparison r m i*g i) ∧
    (ρ*(∑ i, |comparison r m i-m i|))^2 ≤
      M*(ρ*(∑ i, comparison r m i*g i)-ρ*(∑ i, m i*g i)) := by
  intro g M R J
  have he : J = log (l*(∑ j, r j)/(∑ j, m j)) := by
    unfold J R M
    rw [mul_left_comm, mul_div_mul_left _ _ hρ.ne']
  obtain ⟨h₁,h₂,h₃⟩ := comparison_jensen r m hr hm hl
  unfold M
  rw [he,mul_assoc ρ _ (log _),mul_pow]
  refine ⟨mul_le_mul_of_nonneg_left h₁ hρ.le,mul_le_mul_of_nonneg_left h₂ hρ.le,?_⟩
  exact (mul_le_mul_of_nonneg_left h₃ (sq_nonneg ρ)).trans_eq (by unfold g; ring)
end
end Transition.Field
#print axioms Transition.Field.comparison_scaled

