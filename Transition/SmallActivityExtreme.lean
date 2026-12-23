import Transition.SmallActivityPicone
namespace Transition.Relative
open P8Hardcore Finset Real Local
noncomputable section
open Classical
set_option maxHeartbeats 1000000
variable {n : ℕ} (G : Graph n) (u : Fin n → ℝ) (f t : State G → ℝ)

def ratio (X : State G) (i : Fin n) (h : Available G X i) :=
  f (insertState G X i h) / f X

theorem neg_site (hu : ∀ i, 0 < u i) (X : State G) :
    negativeGenerator G u f X = ∑ j, siteRate G u f j X := by
  rw [negativeGenerator_rates G u hu]
  refine sum_congr rfl fun j _ => ?_
  by_cases hj : j ∈ X.val
  · simp [siteRate,hj]
  by_cases h : Available G X j
  · simp only [siteRate,hj,if_false,birthGradient,dif_pos h]
    ring
  simp [siteRate,hj,birthGradient,h]

theorem ratio_grad (hf : ∀ X, 0 < f X)
    (X : State G) (i : Fin n) (h : Available G X i) :
    birthGradient G f i X = (ratio G f X i h-1)*f X := by
  rw [birthGradient,dif_pos h,ratio,sub_mul,div_mul_cancel₀ _ (hf X).ne',one_mul]

theorem common_extreme (hu : ∀ i, 0 < u i) (hf : ∀ X, 0 < f X)
    (X : State G) (i j : Fin n) (hi : Available G X i)
    (he : i ≠ j) (ha : ¬ G.Adj i j) (s : ℝ)
    (hs : ∀ Y (hy : Available G Y i), s*ratio G f Y i hy ≤ s*ratio G f X i hi) :
    0 ≤ s * (siteRate G u f j (insertState G X i hi) -
      ratio G f X i hi * siteRate G u f j X) := by
  let m := ratio G f X i hi
  have hh (Y) (hy : Available G Y i) :
      0 ≤ s*((m-1)*f Y - birthGradient G f i Y) := by
    rw [ratio_grad G f hf Y i hy]
    unfold m
    linarith only [mul_le_mul_of_nonneg_right (hs Y hy) (hf Y).le]
  have hd := siteRate_insert_difference G u f X i j hi
  rw [if_neg he,if_neg ha] at hd
  rw [show siteRate G u f j (insertState G X i hi) =
    siteRate G u (birthGradient G f i) j X + siteRate G u f j X from sub_eq_iff_eq_add.mp hd]
  change 0 ≤ s * (_ + _ - m * _)
  unfold siteRate
  by_cases hj : j ∈ X.val
  · simp only [if_pos hj,ratio_grad G f hf X i hi]
    have hm := hh (eraseState G X j) ((available_erase_iff G X i j he ha).mpr hi)
    unfold m at *
    linarith only [hm]
  simp only [if_neg hj]
  by_cases hj' : Available G X j
  · have hy := (available_insert_iff G X j i hj').mpr ⟨he,ha,hi⟩
    have hm := mul_nonneg (hu j).le (hh _ hy)
    rw [birthGradient,dif_pos hj',ratio_grad G f hf X i hi]
    simp only [show birthGradient G f j X = f (insertState G X j hj') - f X from dif_pos hj']
    unfold m at *
    linarith only [hm]
  simp [birthGradient,hj']

theorem extreme_site (hu : ∀ i, 0 < u i) (hf : ∀ X, 0 < f X)
    (X : State G) (i j : Fin n) (hi : Available G X i)
    (s : ℝ) (hs : ∀ Y (hy : Available G Y i), s*ratio G f Y i hy ≤ s*ratio G f X i hi)
    {L : ℝ} (hb : -L*f X ≤ s*birthGradient G f j X) :
    (if i = j then s*(1+ratio G f X i hi * u i)*birthGradient G f i X else 0) -
      (if G.Adj i j then u j * L * f (insertState G X i hi) else 0) ≤
        s * (siteRate G u f j (insertState G X i hi) - ratio G f X i hi * siteRate G u f j X) := by
  by_cases he : i = j
  · subst j
    have hd := siteRate_insert_difference G u f X i i hi
    rw [if_pos rfl] at hd
    rw [if_pos rfl,if_neg (G.irrefl),sub_zero]
    rw [sub_eq_iff_eq_add.mp hd,siteRate,if_neg hi.1]
    exact le_of_eq (by ring)
  rw [if_neg he]
  by_cases ha : G.Adj i j
  · have hd := siteRate_insert_difference G u f X i j hi
    rw [if_neg he,if_pos ha] at hd
    have hj : j ∉ X.val := fun hm => ((available_iff_neighbors G X i).mp hi).2 j hm ha
    rw [if_pos ha,sub_eq_iff_eq_add.mp hd,siteRate,if_neg hj]
    have hm := mul_le_mul_of_nonneg_left hb
      (mul_nonneg (hu j).le (show 0 ≤ ratio G f X i hi from
        (div_pos (hf _) (hf _)).le))
    have hp : ratio G f X i hi * f X = f (insertState G X i hi) :=
      div_mul_cancel₀ _ (hf X).ne'
    linarith only [hm,congrArg ((u j*L)* ·) hp]
  rw [if_neg ha,sub_zero]
  exact common_extreme G u f hu hf X i j hi he ha s hs
end
end Transition.Relative
#print axioms Transition.Relative.extreme_site
