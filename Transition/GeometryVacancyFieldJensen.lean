import Transition.GeometryVacancyFieldCompare
namespace Transition.Field
noncomputable section
open Real Finset Classical
variable {I : Type} [Fintype I] [Nonempty I]

def scaled (ρ : ℝ) (x : I → ℝ) := ρ*∑ i, x i
def trial (ρ : ℝ) (r : I → ℝ) (i : I) := r i/scaled ρ r

theorem trial_mass (r : I → ℝ) (hr : ∀ i, 0 < r i) {ρ : ℝ} (hρ : 0 < ρ) :
    scaled ρ (trial ρ r) = 1 := by
  have h : 0 < ∑ i, r i := sum_pos (fun j _ => hr j) univ_nonempty
  unfold trial scaled
  rw [← sum_div]
  field_simp

theorem comparison_trial (r m : I → ℝ) {ρ : ℝ} (hρ : 0 < ρ) :
    comparison r m = fun i => scaled ρ m*trial ρ r i := by
  funext i
  unfold comparison trial scaled
  simp only [div_eq_mul_inv,mul_inv_rev]
  calc
    _ = (ρ*ρ⁻¹)*((∑ i, m i)*(∑ i, r i)⁻¹*r i) := by rw [mul_inv_cancel₀ hρ.ne',one_mul]
    _ = _ := by ring

theorem jensen_and_l1 (r m : I → ℝ) (hr : ∀ i, 0 < r i) (hm : ∀ i, 0 < m i)
    {l ρ ε : ℝ} (hl : 0 < l) (hρ : 0 < ρ) :
    let g := fun i => log (l*r i/m i)
    let M := scaled ρ m
    let R := scaled ρ r
    let J := log (l*R/M)
    let A := fun (x : I → ℝ) => scaled ρ (fun i => x i*g i)
    A (trial ρ r) ≤ M+ε →
    A (comparison r m) ≤ M^2+ε →
    M^2-ε ≤ A m →
    J ≤ M+ε ∧ M^2-ε ≤ M*J ∧
    (scaled ρ (fun i => |comparison r m i-m i|))^2 ≤ 2*M*ε := by
  intro g M R J A hq hc hm'
  have hp : 0 < M := mul_pos hρ (sum_pos (fun i _ => hm i) univ_nonempty)
  have hh : A (comparison r m) = M*A (trial ρ r) := by
    rw [comparison_trial r m hρ]
    change ρ*(∑ i, M*trial ρ r i*g i) = M*(ρ*∑ i, trial ρ r i*g i)
    simp only [mul_assoc,← mul_sum]
    ring
  obtain ⟨h₁,h₂,h₃⟩ := comparison_scaled r m hr hm hl hρ
  change A m ≤ M*J at h₁
  change M*J ≤ A (comparison r m) at h₂
  change _ ≤ M*(A (comparison r m)-A m) at h₃
  refine ⟨(le_of_mul_le_mul_left (h₂.trans_eq hh) hp).trans hq,hm'.trans h₁,h₃.trans ?_⟩
  linarith only [mul_le_mul_of_nonneg_left hc hp.le,mul_le_mul_of_nonneg_left hm' hp.le]

theorem f_distance {x M J ε δ : ℝ} (hx : 0 < x) (hm : 0 < M)
    (hj : J ≤ M+ε) (hj' : M^2-ε ≤ M*J)
    (h : |J-(x+log x-log M)| ≤ δ) (hd : 0 ≤ δ) :
    |M-x| ≤ ε+(1+M)*δ := by
  obtain ⟨h₁,h₂⟩ := abs_le.mp h
  have he : 0 ≤ ε := by
    have hh := mul_le_mul_of_nonneg_left hj hm.le
    by_contra! hneg
    linarith only [hj',hh,hneg,mul_neg_of_pos_of_neg hm hneg]
  rcases le_total x M with h₃|h₃
  · rw [abs_of_nonneg (sub_nonneg.mpr h₃)]
    have h₄ := one_sub_inv_le_log_of_pos (div_pos hm hx)
    rw [log_div hm.ne' hx.ne',inv_div] at h₄
    have h₅ := mul_le_mul_of_nonneg_left h₄ hm.le
    rw [mul_sub,mul_one,mul_div_cancel₀ _ hm.ne'] at h₅
    linarith only [h₅,hj',mul_le_mul_of_nonneg_left h₂ hm.le,hd,
      mul_le_mul_of_nonneg_left h₃ hm.le]
  · rw [abs_of_nonpos (sub_nonpos.mpr h₃)]
    linarith only [hj,h₁,log_le_log hm h₃,mul_nonneg hm.le hd]
end
end Transition.Field
#print axioms Transition.Field.jensen_and_l1
#print axioms Transition.Field.f_distance
