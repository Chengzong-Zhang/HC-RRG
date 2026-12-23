import Transition.SmallActivityExtreme
import Transition.SmallActivityCancel
namespace Transition.Relative
open P8Hardcore Finset Real Local
noncomputable section
open Classical
set_option maxHeartbeats 1000000
variable {n : ℕ} (G : Graph n) (u : Fin n → ℝ) (f t : State G → ℝ)


theorem extreme_ineq {z α L : ℝ} {d : ℕ} (hd : DegreeLE G d) (hz : 0 < z)
    (hf : ∀ X, 0 < f X) (ht : Equation G (fun _ => z) f t)
    (he : ∀ X, t X = α * log (f X ^ 2))
    (X : State G) (i : Fin n) (hi : Available G X i)
    (s : ℝ) (hs : ∀ Y (hy : Available G Y i), s*ratio G f Y i hy ≤ s*ratio G f X i hi)
    (hL : 0 ≤ L) (hb : ∀ j, -L*f X ≤ s*birthGradient G f j X) :
    let m := ratio G f X i hi
    s*(1-1/m+z*(m-1)) - d*z*L ≤ s*(2*α*log m) := by
  let m := ratio G f X i hi
  let Y := insertState G X i hi
  let w : Fin n → ℝ := fun _ => z
  have hu : ∀ j, 0 < w j := fun _ => hz
  have hp : m * f X = f Y := div_mul_cancel₀ _ (hf X).ne'
  have hm : 0 < m := div_pos (hf Y) (hf X)
  have hc := sum_le_sum (s := univ) fun j _ =>
    extreme_site G w f hu hf X i j hi s hs (hb j)
  have ht' : Equation G w f t := ht
  rw [sum_sub_distrib,← sum_filter (p := G.Adj i),← mul_sum,sum_sub_distrib,← mul_sum,
    ← neg_site G w f hu,← neg_site G w f hu,ht' _,ht' _] at hc
  have hw : (∑ j ∈ univ.filter (G.Adj i), w j * L * f Y) ≤ d*z*L*f Y := by
    simp only [w,sum_const,nsmul_eq_mul]
    have hn : ((univ.filter (G.Adj i)).card : ℝ) ≤ d :=
      Nat.cast_le.mpr (Part.deg_bound G univ hd i)
    have hy := hf Y
    exact (mul_le_mul_of_nonneg_right hn (by positivity : 0 ≤ z*L*f Y)).trans_eq (by ring)
  have hg : (1+m*z)*birthGradient G f i X = (1-1/m+z*(m-1))*f Y := by
    rw [ratio_grad G f hf X i hi]
    change (1+m*z)*((m-1)*f X) = _
    rw [← hp]
    field_simp
    ring
  have hlog : t Y - t X = 2*α*log m := by
    rw [he,he,log_increment (hf X) (hf Y)]
    rfl
  have hx : t Y*f Y - m*(t X*f X) = (2*α*log m)*f Y := by
    rw [← hlog,← hp]
    ring
  rw [show (∑ j, if i = j then s*(1+ratio G f X i hi * w i)*birthGradient G f i X else 0) =
      s*((1+m*z)*birthGradient G f i X) by simp [m,w,mul_assoc],hg,hx] at hc
  change s*(1-1/m+z*(m-1)) - d*z*L ≤ s*(2*α*log m)
  exact le_of_mul_le_mul_right (by linarith only [hc,hw]) (hf Y)

theorem extreme_at (X : State G) (i : Fin n) (hi : Available G X i) (s : ℝ) :
    ∃ Y, ∃ hy : Available G Y i, ∀ Z (hz : Available G Z i),
      s*ratio G f Z i hz ≤ s*ratio G f Y i hy := by
  let F : {Y : State G // Available G Y i} → ℝ := fun Y => s*ratio G f Y.val i Y.property
  obtain ⟨Y,_,h⟩ := exists_max_image univ F ⟨⟨X,hi⟩,mem_univ _⟩
  exact ⟨Y.val,Y.property,fun Z hz => h ⟨Z,hz⟩ (mem_univ _)⟩

theorem upper {z α : ℝ} {d : ℕ} (hd : DegreeLE G d) (hz : 0 < z)
    (ha : 0 ≤ α) (ha' : 2*α ≤ z/2)
    (hf : ∀ X, 0 < f X) (ht : Equation G (fun _ => z) f t)
    (he : ∀ X, t X = α * log (f X ^ 2)) :
    RatioUpper G f (1+2*d) := by
  intro X i hi
  obtain ⟨Y,hy,hs⟩ := extreme_at G f X i hi 1
  have hb (j) : -(1:ℝ)*f Y ≤ 1*birthGradient G f j Y := by
    by_cases h : Available G Y j
    · rw [birthGradient,dif_pos h]
      linarith only [hf (insertState G Y j h)]
    rw [birthGradient,dif_neg h]
    linarith only [hf Y]
  let m := ratio G f Y i hy
  have hm : 0 < m := div_pos (hf _) (hf _)
  have hi' : ratio G f X i hi ≤ m := by simpa [m] using hs X hi
  refine hi'.trans ?_
  by_cases h : 1 ≤ m
  · have hx := extreme_ineq G f t hd hz hf ht he Y i hy 1 hs zero_le_one hb
    change 1*(1-1/m+z*(m-1)) - d*z*1 ≤ 1*(2*α*log m) at hx
    have hp := (mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos hm)
      (by positivity : 0 ≤ 2*α)).trans (mul_le_mul_of_nonneg_right ha' (sub_nonneg.mpr h))
    have hq : 1/m ≤ 1 := (div_le_one hm).mpr h
    exact le_of_mul_le_mul_left (by linarith only [hx,hp,hq]) hz
  exact (le_of_not_ge h).trans (by simp)

theorem lower {z α : ℝ} {d : ℕ} (hd : DegreeLE G d) (hz : 0 < z) (hz' : z ≤ 1.05)
    (ha : 0 ≤ α) (ha' : 2*α ≤ z/2) (ha'' : 2*α ≤ 1/2)
    (hf : ∀ X, 0 < f X) (ht : Equation G (fun _ => z) f t)
    (he : ∀ X, t X = α * log (f X ^ 2))
    (X : State G) (i : Fin n) (hi : Available G X i) :
    1/ratio G f X i hi ≤ 1+4.2*(d:ℝ)^2 := by
  have hu := upper G f t hd hz ha ha' hf ht he
  obtain ⟨Y,hy,hs⟩ := extreme_at G f X i hi (-1)
  have hb (j) : -(2*(d:ℝ))*f Y ≤ (-1)*birthGradient G f j Y := by
    by_cases h : Available G Y j
    · rw [ratio_grad G f hf Y j h]
      have hj : ratio G f Y j h ≤ 1+2*d := hu Y j h
      linarith only [mul_le_mul_of_nonneg_right hj (hf Y).le]
    rw [birthGradient,dif_neg h]
    have hq := hf Y
    simp only [neg_mul,mul_zero,neg_nonpos]
    positivity
  let m := ratio G f Y i hy
  have hm : 0 < m := div_pos (hf _) (hf _)
  have hi' : m ≤ ratio G f X i hi := by simpa [m] using hs X hi
  refine (one_div_le_one_div_of_le hm hi').trans ?_
  by_cases h : m ≤ 1
  · have hx := extreme_ineq G f t hd hz hf ht he Y i hy (-1) hs (by positivity) hb
    change -1*(1-1/m+z*(m-1)) - d*z*(2*d) ≤ -1*(2*α*log m) at hx
    have hp := (mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos (one_div_pos.mpr hm))
      (by positivity : 0 ≤ 2*α)).trans (mul_le_mul_of_nonneg_right ha''
        (sub_nonneg.mpr ((one_le_div hm).mpr h)))
    rw [show log (1/m) = -log m by rw [one_div,log_inv]] at hp
    linarith only [hx,hp,mul_le_mul_of_nonneg_left hz' (sq_nonneg (d:ℝ)),
      mul_le_mul_of_nonneg_left h hz.le]
  exact ((div_le_one hm).mpr (le_of_not_ge h)).trans (by simp [mul_nonneg (by norm_num : (0:ℝ) ≤ 4.2) (sq_nonneg (d:ℝ))])
end
end Transition.Relative

#print axioms Transition.Relative.upper
#print axioms Transition.Relative.lower