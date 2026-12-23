import Transition.WeakSpectralNear

namespace Transition.WeakSpectral
open Classical Finset Real
noncomputable section

variable {V : Type} [Fintype V]

/-- A dyadic decomposition extends the cut estimate to arbitrary signed
vectors. The distant levels are paid for by absolute row sums. -/
theorem quadratic_of_rectangles (A : V → V → ℝ) {α D : ℝ}
    (hα : 0 ≤ α) (hD : 0 ≤ D) (h : RectangleBound A α)
    (hsym : ∀ u v, A u v = A v u) (hrow : ∀ u, ∑ v, |A u v| ≤ D)
    (x : V → ℝ) (R : ℕ) :
    |∑ u, ∑ v, x u*A u v*x v| ≤
      (16*α*(2*(R:ℝ)+1)+2*D/(2:ℝ)^R)*∑ u, (x u)^2 := by
  let S := univ.filter fun u => x u ≠ 0
  have hx (u : V) (hu : u ∈ S) : x u ≠ 0 := (mem_filter.mp hu).2
  let lev (u : V) : ℤ := if h : x u = 0 then 0 else (dyadic_level (x u) h).choose
  have hlev (u : V) (hu : u ∈ S) : (2:ℝ)^(lev u) ≤ |x u| ∧ |x u| < (2:ℝ)^(lev u+1) := by
    simp only [lev,dif_neg (hx u hu)]
    exact (dyadic_level (x u) (hx u hu)).choose_spec
  let J := S.image lev
  let C (i : ℤ) := S.filter (fun u => lev u = i)
  let w (i : ℤ) := sqrt (∑ u ∈ C i, (x u)^2)
  let f (u v : V) := x u*A u v*x v
  have hf (u v : V) : f u v = f v u := by unfold f; rw [hsym u v]; ring
  have hmap (u : V) (hu : u ∈ S) : lev u ∈ J := mem_image_of_mem _ hu
  have hsum : (∑ i ∈ J, (w i)^2) = ∑ u ∈ S, (x u)^2 := by
    simp only [w,sq_sqrt (sum_nonneg fun u _ => sq_nonneg (x u)),C]
    exact sum_fiberwise_of_maps_to hmap _
  let close (u v : V) := |lev u-lev v| ≤ (R:ℤ)
  let far (u v : V) := lev v+(R:ℤ) < lev u
  let P := ∑ u ∈ S, ∑ v ∈ S, if far u v then f u v else 0
  let Q := ∑ u ∈ S, ∑ v ∈ S, if close u v then f u v else 0
  have hsplit : (∑ u ∈ S, ∑ v ∈ S, f u v) = Q+P+P := by
    have hp : (∑ u ∈ S, ∑ v ∈ S, if far v u then f u v else 0) = P := by
      rw [sum_comm]
      exact sum_congr rfl fun u _ => sum_congr rfl fun v _ => by rw [hf]
    calc
      _ = Q+P+(∑ u ∈ S, ∑ v ∈ S, if far v u then f u v else 0) := by
        unfold Q P
        simp only [← sum_add_distrib]
        refine sum_congr rfl fun u _ => sum_congr rfl fun v _ => ?_
        by_cases hclose : close u v
        · unfold close at hclose
          have ⟨hl,hr⟩ := abs_le.mp hclose
          have hn₁ : ¬ far u v := by unfold far; omega
          have hn₂ : ¬ far v u := by unfold far; omega
          simp [close,hclose,hn₁,hn₂]
        · by_cases h₁ : far u v
          · have h₂ : ¬ far v u := by unfold far at *; omega
            simp [hclose,h₁,h₂]
          · have h₂ : far v u := by
              by_contra h
              apply hclose
              unfold close far at *
              exact abs_le.mpr ⟨by omega,by omega⟩
            simp [hclose,h₁,h₂]
      _ = _ := by rw [hp]
  have hfar : |P| ≤ D/(2:ℝ)^R * ∑ u ∈ S, (x u)^2 := by
    unfold P
    refine (abs_sum_le_sum_abs _ _).trans ?_
    rw [mul_sum]
    refine sum_le_sum fun u hu => (abs_sum_le_sum_abs _ _).trans ?_
    calc
      _ ≤ ∑ v ∈ S, |A u v| *((x u)^2/(2:ℝ)^R) := by
        refine sum_le_sum fun v hv => ?_
        by_cases hv' : far u v
        · rw [if_pos hv',show |f u v| = |A u v| *(|x u| *|x v|) by
            simp only [f,abs_mul]; ring]
          refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
          have hvR : (lev v+1)+(R:ℤ) ≤ lev u := by unfold far at hv'; omega
          have hp := zpow_le_zpow_right₀ (by norm_num : (1:ℝ) ≤ 2) hvR
          rw [zpow_add₀ (by norm_num : (2:ℝ) ≠ 0),zpow_natCast] at hp
          have hpos : 0 < (2:ℝ)^R := by positivity
          have hsize := ((hlev v hv).2.le.trans
            ((le_div_iff₀ hpos).mpr (hp.trans (hlev u hu).1)))
          have hxv := mul_le_mul_of_nonneg_left hsize (abs_nonneg (x u))
          rwa [← mul_div_assoc,← pow_two,sq_abs] at hxv
        · rw [if_neg hv',abs_zero]
          positivity
      _ = (∑ v ∈ S, |A u v|)*((x u)^2/(2:ℝ)^R) := by rw [sum_mul]
      _ ≤ D/(2:ℝ)^R*(x u)^2 := by
        have hsub := sum_le_sum_of_subset_of_nonneg (subset_univ S)
          (fun v _ _ => abs_nonneg (A u v))
        exact (mul_le_mul_of_nonneg_right (hsub.trans (hrow u)) (by positivity)).trans_eq (by ring)
  have hnear : |Q| ≤ 16*α*(2*(R:ℝ)+1)*∑ u ∈ S, (x u)^2 := by
    have he : Q = ∑ i ∈ J, ∑ j ∈ near J R i, ∑ u ∈ C i, ∑ v ∈ C j, f u v := by
      unfold Q
      rw [← sum_fiberwise_of_maps_to hmap (fun u => ∑ v ∈ S, if close u v then f u v else 0)]
      refine sum_congr rfl fun i _ => ?_
      rw [sum_comm (s := near J R i)]
      refine sum_congr rfl fun u hu => ?_
      have hu' : lev u = i := (mem_filter.mp hu).2
      rw [← sum_fiberwise_of_maps_to hmap (fun v => if close u v then f u v else 0)]
      simp only [near]
      rw [sum_filter (s := J)]
      refine sum_congr rfl fun j _ => ?_
      by_cases hj : |i-j| ≤ (R:ℤ)
      · rw [if_pos hj]
        refine sum_congr rfl fun v hv => ?_
        simp [close,hu',(mem_filter.mp hv).2,hj]
      · rw [if_neg hj]
        refine sum_eq_zero fun v hv => ?_
        simp [close,hu',(mem_filter.mp hv).2,hj]
    rw [he]
    refine (abs_sum_le_sum_abs _ _).trans ?_
    calc
      _ ≤ ∑ i ∈ J, ∑ j ∈ near J R i, 16*α*w i*w j := by
        refine sum_le_sum fun i _ => (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j _ => ?_)
        exact dyadic_rectangle hα h (C i) (C j) x i j
          (fun u hu => by
            obtain ⟨hu,heq⟩ := mem_filter.mp hu
            have hh := hlev u hu
            rw [heq] at hh
            exact ⟨hh.1,hh.2.le⟩)
          (fun v hv => by
            obtain ⟨hv,heq⟩ := mem_filter.mp hv
            have hh := hlev v hv
            rw [heq] at hh
            exact ⟨hh.1,hh.2.le⟩)
      _ = (16*α)*∑ i ∈ J, ∑ j ∈ near J R i, w i*w j := by simp_rw [mul_sum,mul_assoc]
      _ ≤ _ := by
        rw [← hsum]
        exact (mul_le_mul_of_nonneg_left (near_product_sum J R w)
          (show 0 ≤ 16*α by positivity)).trans_eq (by ring)
  have hfull : (∑ u, ∑ v, f u v) = ∑ u ∈ S, ∑ v ∈ S, f u v := by
    unfold S
    simp only [sum_filter]
    refine sum_congr rfl fun u _ => ?_
    by_cases hu : x u = 0
    · simp [hu,f]
    · simp only [hu,ne_eq,not_false_eq_true,if_true]
      exact sum_congr rfl fun v _ => by by_cases hv : x v = 0 <;> simp [hv,f]
  change |∑ u, ∑ v, f u v| ≤ _
  rw [hfull,hsplit]
  have hnorm : (∑ u ∈ S, (x u)^2) ≤ ∑ u, (x u)^2 :=
    sum_le_sum_of_subset_of_nonneg (subset_univ S) (fun _ _ _ => sq_nonneg _)
  refine ((abs_add_le _ _).trans (add_le_add_right (abs_add_le _ _) _)).trans ?_
  exact (add_le_add (add_le_add hnear hfar) hfar).trans
    ((by ring : _ = (16*α*(2*(R:ℝ)+1)+2*D/(2:ℝ)^R)*∑ u ∈ S, (x u)^2).le.trans
      (mul_le_mul_of_nonneg_left hnorm (by positivity)))

end
end Transition.WeakSpectral

#print axioms Transition.WeakSpectral.quadratic_of_rectangles
