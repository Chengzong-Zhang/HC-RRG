import Transition.GeometryCritical
namespace Transition.Field.Fine.Cut
noncomputable section
open Real P8Hardcore Finset Classical Filter
variable {n d : ℕ} {G : Graph n} {S T : Finset (Fin n)}
variable {A B C M m τ η : ℝ} {x y w : Fin n → ℝ}


def potential (τ : ℝ) (x : Fin n → ℝ) := ∑ i, ((x i)^2+τ*x i)

def Rule (w x : Fin n → ℝ) (A B C M τ η : ℝ) :=
  |∑ i, x i*w i| ≤ A*(∑ i, x i)+B*(potential τ x/η+η*(log (M+τ)-log τ))+C*M

theorem layer_price (hm : 0 ≤ m) (hu : m ≤ M) (ht : 0 < τ) (he : 0 < η)
    {u : ℝ} (h : 0 ≤ u) :
    (M-m)*√u ≤ ((M^2+τ*M)-(m^2+τ*m))*u/η+η*(log (M+τ)-log (m+τ)) := by
  have hm' : 0 < m+τ := by positivity
  have hM' : 0 < M+τ := hm'.trans_le (add_le_add hu le_rfl)
  have hlog : (M-m)/(M+τ) ≤ log (M+τ)-log (m+τ) := by
    have h₁ := log_le_sub_one_of_pos (div_pos hm' hM')
    rw [log_div hm'.ne' hM'.ne'] at h₁
    rw [show M-m = (M+τ)-(m+τ) by ring,sub_div,div_self hM'.ne']
    linarith only [h₁]
  have h₂ : √u ≤ (M+τ)*u/η + η/(M+τ) := by
    field_simp
    apply (le_div_iff₀ (mul_pos he hM')).mpr
    linarith only [sq_nonneg ((M+τ)*√u-η),congrArg (fun z => (M+τ)^2*z) (sq_sqrt h),
      mul_nonneg (mul_nonneg hM'.le (sqrt_nonneg u)) he.le]
  refine (mul_le_mul_of_nonneg_left h₂ (sub_nonneg.mpr hu)).trans ?_
  rw [mul_add]
  apply add_le_add
  · rw [← mul_div_assoc]
    apply div_le_div_of_nonneg_right _ he.le
    linarith only [mul_nonneg (mul_nonneg hm (sub_nonneg.mpr hu)) h]
  · exact le_trans (le_of_eq (by ring)) (mul_le_mul_of_nonneg_left hlog he.le)

theorem layer_delta (m M : ℝ) (h : ∀ i, x i ≤ m ∨ x i = M)
    (f : ℝ → ℝ) (w : Fin n → ℝ) :
    let S := univ.filter fun i => m < x i
    (∑ i, f (x i)*w i) = (∑ i, f (min (x i) m)*w i)+(f M-f m)*(∑ i ∈ S, w i) := by
  intro S
  rw [mul_sum,show S = univ.filter (fun i => m < x i) by rfl,sum_filter,← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  by_cases hi : m < x i
  · rw [if_pos hi,min_eq_right hi.le,(h i).resolve_left (not_le.mpr hi)]
    ring
  · rw [if_neg hi,min_eq_left (le_of_not_gt hi),add_zero]

theorem layer_step (hm : 0 ≤ m) (hu : m ≤ M) (ht : 0 < τ) (he : 0 < η) (hb : 0 ≤ B)
    (h : ∀ i, x i ≤ m ∨ x i = M)
    (hw : ∀ S : Finset (Fin n), |∑ i ∈ S, w i| ≤ A*S.card+B*√(S.card:ℝ)+C)
    (hr : Rule w (fun i => min (x i) m) A B C m τ η) :
    Rule w x A B C M τ η := by
  let S := univ.filter fun i => m < x i
  have h₁ := layer_delta m M h id w
  have h₂ := layer_delta m M h id (fun _ => 1)
  have h₃ := layer_delta m M h (fun z => z^2+τ*z) (fun _ => 1)
  simp only [id_eq,mul_one,sum_const,nsmul_eq_mul] at h₁ h₂ h₃
  have h₄ := mul_le_mul_of_nonneg_left (hw S) (sub_nonneg.mpr hu)
  have h₅ := mul_le_mul_of_nonneg_left (layer_price hm hu ht he (Nat.cast_nonneg S.card)) hb
  unfold Rule potential at hr ⊢
  rw [h₁,h₂,h₃,add_div]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_of_nonneg (sub_nonneg.mpr hu)]
  unfold S at h₄ h₅
  linarith only [hr,h₄,h₅]

end
end Transition.Field.Fine.Cut
#print axioms Transition.Field.Fine.Cut.layer_step

