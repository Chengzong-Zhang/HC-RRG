import Transition.GeometryVacancyFineUnion
namespace Transition.Field.Fine
noncomputable section
open Real P8Hardcore Finset Classical Filter
variable {n d : ℕ} {G : Graph n} {S T : Finset (Fin n)}
variable {s t u e p θ D : ℝ}

theorem scales (hd : 0 < d) :
    1/(d:ℝ) ≤ power d (-0.01) ∧ power d (-0.02) ≤ power d (-0.01) := by
  have h₁ : (1:ℝ) ≤ d := by exact_mod_cast hd
  constructor
  · rw [one_div,← Real.rpow_neg_one]
    exact rpow_le_rpow_of_exponent_le h₁ (by norm_num)
  exact rpow_le_rpow_of_exponent_le h₁ (by norm_num)

theorem sizes_upper (hd : 0 < d) (hL : 100000000 ≤ L d) (hs : Scale d s)
    (ht : 1.95*L d ≤ t) (hu : 0 ≤ u) (he : e ≤ 0.000000003*L d*u)
    (hj : Joint d t u e) (h₀ : Joint d t 0 0) :
    t ≤ s+power d (-0.01) ∧ u ≤ 1.1*max 0 (s-t)+power d (-0.01) := by
  obtain ⟨s',hs',_,hs''⟩ := scale_exists_bounds hd hL
  rw [scale_unique hd hs' hs] at hs''
  have hp : 0 < L d := by linarith
  have ht' : 0 < t := by linarith
  have hf := joint_tangent hd hs ht'
  obtain ⟨h₁,h₂⟩ := scales hd
  have h₃ : 0 < power d (-0.01) := rpow_pos_of_pos (Nat.cast_pos.mpr hd) _
  constructor
  · unfold Joint at h₀
    simp only [mul_zero,zero_mul,add_zero,sub_zero] at h₀
    by_contra! h
    linarith only [h₀,hf,h₁,h,mul_nonneg hs.1.le (show 0 ≤ t-s by linarith)]
  · have he' : log 1000*e ≤ 0.00001*L d*u := by
      have hh := mul_le_mul_of_nonneg_left he (log_nonneg (by norm_num : (1:ℝ) ≤ 1000))
      linarith only [hh,mul_le_mul_of_nonneg_right
        (log_le_sub_one_of_pos (by norm_num : (0:ℝ)<1000)) (mul_nonneg hp.le hu),
        mul_nonneg hp.le hu]
    have hu' := joint_entropy hd hu
    have h₄ : 0.92*L d*u ≤ (1+s/2)*max 0 (s-t)+2*power d (-0.01) := by
      unfold Joint at hj
      linarith only [hj,hf,hu',he',h₁,h₂,mul_le_mul_of_nonneg_right ht hu,
        mul_nonneg hp.le hu,mul_le_mul_of_nonneg_left (le_max_right (0:ℝ) (s-t))
          (by linarith [hs.1] : 0 ≤ 1+s/2)]
    apply le_of_mul_le_mul_left _ (by positivity : 0 < 0.92*L d)
    have h₅ : 1+s/2 ≤ 0.92*L d*1.1 := by linarith
    linarith only [h₄,mul_le_mul_of_nonneg_right h₅ (le_max_left (0:ℝ) (s-t)),
      mul_le_mul_of_nonneg_right (by linarith : 2 ≤ 0.92*L d) h₃.le]

theorem saturation (hd : 0 < d) (hL : 100000000 ≤ L d) (hs : Scale d s)
    (ht : 1.95*L d ≤ t) (hu : 0 ≤ u) (he : e ≤ 0.000000003*L d*u)
    (hj : Joint d t u e) (h₀ : Joint d t 0 0)
    (hθ : 0.4995 ≤ θ) (hθ' : θ ≤ 0.5001) (hp : p ≤ θ*t-D+0.35*u) :
    (t ≤ s+power d (-0.01) ∧ u ≤ 1.1*max 0 (s-t)+power d (-0.01)) ∧
    p ≤ θ*s-D-0.04*max 0 (s-t)+power d (-0.01) := by
  obtain ⟨h₁,h₂⟩ := sizes_upper hd hL hs ht hu he hj h₀
  refine ⟨⟨h₁,h₂⟩,?_⟩
  have h₃ : 0 < power d (-0.01) := rpow_pos_of_pos (Nat.cast_pos.mpr hd) _
  have h₄ : θ*t ≤ θ*s-0.4995*max 0 (s-t)+0.5001*power d (-0.01) := by
    rcases le_total t s with h|h
    · rw [max_eq_right (sub_nonneg.mpr h)]
      linarith only [mul_le_mul_of_nonneg_right hθ (sub_nonneg.mpr h),h₃]
    · rw [max_eq_left (sub_nonpos.mpr h)]
      linarith only [mul_le_mul_of_nonneg_right hθ' (sub_nonneg.mpr h),h₁]
  linarith only [h₂,h₃,h₄,hp,le_max_left (0:ℝ) (s-t)]

end
end Transition.Field.Fine
#print axioms Transition.Field.Fine.saturation
