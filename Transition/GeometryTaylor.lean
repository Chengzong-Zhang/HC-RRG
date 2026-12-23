import Transition.GeometryDiff

namespace Transition
noncomputable section
open Real Filter Set
open scoped Topology

/-- Taylor with exact intermediate point, including zero displacement. -/
theorem quadratic_mvt (f f' f'' : ℝ → ℝ) (a t : ℝ)
    (h₁ : ∀ u ∈ Icc (0:ℝ) 1, HasDerivAt f (f' (a+u*t)) (a+u*t))
    (h₂ : ∀ u ∈ Icc (0:ℝ) 1, HasDerivAt f' (f'' (a+u*t)) (a+u*t)) :
    ∃ u ∈ Icc (0:ℝ) 1,
      f (a+t) = f a + f' a*t + f'' (a+u*t)*t^2/2 := by
  let F (u : ℝ) := f (a+u*t) - f' a*(u*t)
  let G (u : ℝ) := f' (a+u*t)
  have ht (u : ℝ) : HasDerivAt (fun y => y*t) t u := by
    simpa using (hasDerivAt_id' u).mul_const t
  have hd (u : ℝ) (hu : u ∈ Icc (0:ℝ) 1) :
      HasDerivAt F ((G u-f' a)*t) u := by
    rw [sub_mul]
    exact ((h₁ u hu).comp u ((ht u).const_add a)).sub ((ht u).const_mul (f' a))
  have he (u : ℝ) (hu : u ∈ Icc (0:ℝ) 1) :
      HasDerivAt G (f'' (a+u*t)*t) u := (h₂ u hu).comp u ((ht u).const_add a)
  obtain ⟨c,hc,hc'⟩ := exists_ratio_hasDerivAt_eq_ratio_slope F (fun u => (G u-f' a)*t)
    zero_lt_one (fun u hu => (hd u hu).continuousAt.continuousWithinAt)
    (fun u hu => hd u (Ioo_subset_Icc_self hu)) (fun u => u^2) (fun u => 2*u)
    (continuousOn_id.pow 2) (fun u _ => by simpa using (hasDerivAt_id' u).pow 2)
  have hsub : Icc (0:ℝ) c ⊆ Icc (0:ℝ) 1 := Icc_subset_Icc_right hc.2.le
  obtain ⟨u,hu,hu'⟩ := exists_hasDerivAt_eq_slope G (fun y => f'' (a+y*t)*t)
    hc.1 (fun y hy => (he y (hsub hy)).continuousAt.continuousWithinAt)
    (fun y hy => he y (hsub (Ioo_subset_Icc_self hy)))
  refine ⟨u,hsub (Ioo_subset_Icc_self hu),?_⟩
  rw [eq_div_iff (sub_ne_zero.mpr hc.1.ne')] at hu'
  simp only [F,G,zero_mul,one_mul,mul_zero,add_zero,sub_zero,zero_pow (by norm_num : 2 ≠ 0),
    one_pow] at hc' hu'
  apply mul_left_cancel₀ hc.1.ne'
  linarith only [hc',congrArg (· * t) hu']

theorem slope_taylor {d : ℕ} {s b a t : ℝ} (ha : 0 < a) (hx : 0 < a+t)
    (hz : slope d s a b = 0) (hd : slopeX s a b = 0) :
    ∃ u ∈ Icc (0:ℝ) 1,
      slope d s (a+t) b = (1/(a+u*t)^2 - s*logisticDD (b-(a+u*t)))*t^2/2 := by
  have hp (u : ℝ) (hu : u ∈ Icc (0:ℝ) 1) : 0 < a+u*t := by
    rcases hu.1.eq_or_lt with h|h
    · rw [← h,zero_mul,add_zero]; exact ha
    linarith only [mul_pos hx h, mul_nonneg (sub_nonneg.mpr hu.2) ha.le]
  obtain ⟨u,hu,h⟩ := quadratic_mvt (fun x => slope d s x b) (fun x => slopeX s x b)
    (fun x => 1/x^2 - s*logisticDD (b-x)) a t
    (fun u hu => slope_x_deriv d s b (hp u hu))
    (fun u hu => slope_xx_deriv s b (hp u hu))
  exact ⟨u,hu,by simpa only [hd,hz,zero_mul,zero_add] using h⟩

theorem slope_shift (d : ℕ) (s x b v : ℝ) :
    ∃ u ∈ Icc (0:ℝ) 1,
      slope d s x (b+v) = slope d s x b + v*(1-s*logisticD (b+u*v-x)) := by
  have hd (t : ℝ) : HasDerivAt (fun u => slope d s x (b+u*v))
      (slopeB s x (b+t*v)*v) t :=
    HasDerivAt.comp (h₂ := fun y => slope d s x y) (h := fun u => b+u*v) t (slope_b_deriv d s x (b+t*v))
      ((show HasDerivAt (fun y => y*v) v t by simpa using (hasDerivAt_id' t).mul_const v).const_add b)
  obtain ⟨u,hu,h⟩ := exists_hasDerivAt_eq_slope _ (fun t => slopeB s x (b+t*v)*v)
    zero_lt_one (fun t _ => (hd t).continuousAt.continuousWithinAt) (fun t _ => hd t)
  simp only [slopeB,zero_mul,one_mul,sub_zero,add_zero,div_one] at h
  exact ⟨u,Ioo_subset_Icc_self hu,by linarith only [h]⟩

end
end Transition
