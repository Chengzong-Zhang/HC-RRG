import Transition.SmallActivityDirection
import Transition.SmallActivityCap
namespace Transition.Angle
open P8Hardcore Finset Real Amp Local
noncomputable section
open Classical
set_option maxHeartbeats 800000
variable {n : ℕ} (G : Graph n) (u : Fin n → ℝ) (g : Field G)

variable (W : ℝ) {B δ : ℝ}

theorem high_card (hu : ∀ i, 0 < u i) (hw : 0 < W) (hb : 0 < B) (X : State G) :
    B^2 * ((support G (heavy G u g W (√n/B)) X).card:ℝ) ≤ n := by
  let S := support G (heavy G u g W (√n/B)) X
  have h (i) (hi : i ∈ S) : B^2 ≤ n*(dir G u g i X)^2 := by
    have hgt : 1 < √n/B * |dir G u g i X| := by
      by_contra! hn
      have he := zero_angle W (√n/B) hw (by positivity) hn
      exact (mem_filter.mp hi).2 (by simp [heavy,he])
    rw [div_mul_eq_mul_div,lt_div_iff₀ hb,one_mul] at hgt
    have hm := pow_le_pow_left₀ hb.le hgt.le 2
    rwa [mul_pow,sq_sqrt (Nat.cast_nonneg _),sq_abs] at hm
  rw [mul_comm,← nsmul_eq_mul,← sum_const]
  refine (sum_le_sum h).trans ?_
  rw [← mul_sum]
  refine mul_le_of_le_one_right (Nat.cast_nonneg _) ?_
  exact (sum_le_sum_of_subset_of_nonneg (subset_univ S) (fun _ _ _ => sq_nonneg _)).trans
    (dir_sq G u g hu X)

theorem high_support (hu : ∀ i, 0 < u i) (hw : 0 < W) (hδ : 0 < δ) (hb : 1/√δ ≤ B) :
    Supported G (heavy G u g W (√n/B)) (δ*n) := by
  have hb' : 0 < B := lt_of_lt_of_le (by positivity) hb
  have hh := pow_le_pow_left₀ zero_le_one ((div_le_iff₀ (sqrt_pos.mpr hδ)).mp hb) 2
  rw [one_pow,mul_pow,sq_sqrt hδ.le] at hh
  intro X
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos hb')
  rw [← mul_assoc]
  exact (high_card G u g W hu hw hb' X).trans (le_mul_of_one_le_left (Nat.cast_nonneg _) hh)

theorem low_cap (hu : ∀ i, 0 < u i) (hw : 0 < W) (hb : 0 < B)
    (X : State G) (i : Fin n) :
    mass G u (light G u g W (√n/B)) X i ≤ B^2 * exp (2*W) * Q G u g X / n := by
  have hn : (0:ℝ) < n := by exact_mod_cast (show 0 < n from (Nat.zero_le _).trans_lt i.isLt)
  have hq : 0 ≤ Q G u g X := sum_nonneg fun j _ => mass_nonneg G u g X hu j
  by_cases h : exp W ≤ √n/B * |dir G u g i X|
  · rw [mass,light,full_angle W _ hw h,cos_pi_div_two,mul_zero,sq,zero_mul,mul_zero]
    positivity
  have h' := lt_of_not_ge h
  rw [div_mul_eq_mul_div,div_lt_iff₀ hb] at h'
  have hm := pow_le_pow_left₀ (by positivity) h'.le 2
  rw [mul_pow,mul_pow,sq_sqrt (Nat.cast_nonneg _),sq_abs] at hm
  have hl : mass G u (light G u g W (√n/B)) X i ≤ mass G u g X i := by
    rw [mass,mass]
    have he := squares G u g W (√n/B) i X
    exact mul_le_mul_of_nonneg_left ((le_add_of_nonneg_right (sq_nonneg _)).trans_eq he) (hu i).le
  refine hl.trans ?_
  rw [mass,← scaled_sq G u g hu,← factor G u g hu,mul_pow,rad_sq G u g hu,
    le_div_iff₀ hn,show exp (2*W) = exp W ^ 2 by rw [two_mul,exp_add,sq]]
  linarith only [mul_le_mul_of_nonneg_right hm hq]
end
end Transition.Angle
#print axioms Transition.Angle.high_support
#print axioms Transition.Angle.low_cap
