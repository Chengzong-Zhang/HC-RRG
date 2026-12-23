import Transition.SmallActivityPicone
namespace Transition.Relative
open P8Hardcore Finset Real Local
noncomputable section
open Classical
set_option maxHeartbeats 1000000
variable {n : ℕ} (G : Graph n) (u : Fin n → ℝ) (f t : State G → ℝ)

def RatioUpper (B : ℝ) := ∀ X i (hi : Available G X i), f (insertState G X i hi) / f X ≤ B

def remainder := mean (hardCore G u) (fun X => ∑ i, if h : Available G X i then
  let y := f (insertState G X i h)
  u i * ((y-f X)*y*log (y/f X)) else 0)

def potential (g : Field G) := mean (hardCore G u) (fun X => t X * Amp.Q G u g X)

theorem ratio_log {x y B : ℝ} (hx : 0 < x) (hy : 0 < y) (hB : 1 ≤ B) (hr : y/x ≤ B) :
    0 ≤ (y-x)*y*log (y/x) ∧ (y-x)*y*log (y/x) ≤ B*(y-x)^2 := by
  rcases le_total x y with h|h
  · have h1 := mul_nonneg (sub_nonneg.mpr h) hy.le
    refine ⟨mul_nonneg h1 (log_nonneg ((one_le_div hx).mpr h)),?_⟩
    exact (mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos (div_pos hy hx)) h1).trans
      (by
        refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right hr (sq_nonneg _))
        field_simp
        ring)
  rw [show log (y/x) = - log (x/y) by rw [log_div hy.ne' hx.ne',log_div hx.ne' hy.ne'];ring,
    show (y-x)*y*(-log (x/y)) = (x-y)*y*log (x/y) by ring]
  have h1 := mul_nonneg (sub_nonneg.mpr h) hy.le
  refine ⟨mul_nonneg h1 (log_nonneg ((one_le_div hy).mpr h)),?_⟩
  refine (mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos (div_pos hx hy)) h1).trans ?_
  refine le_trans (le_of_eq ?_) (le_mul_of_one_le_left (sq_nonneg _) hB)
  field_simp
  ring

theorem remainder_bounds (hu : ∀ i, 0 < u i) (hf : ∀ X, 0 < f X)
    {B : ℝ} (hB : 1 ≤ B) (hr : RatioUpper G f B) :
    0 ≤ remainder G u f ∧ remainder G u f ≤ B * birthEnergy G u f := by
  rw [remainder,Amp.mean_idx]
  unfold mean birthEnergy
  constructor
  · refine sum_nonneg fun X _ => mul_nonneg (hardCore_pos G u hu X).le ?_
    dsimp only
    refine sum_nonneg fun i _ => ?_
    split
    next h => exact mul_nonneg (hu i).le (ratio_log (hf X) (hf _) hB (hr X i h)).1
    exact le_rfl
  rw [mul_sum]
  refine sum_le_sum fun X _ => ?_
  rw [mul_left_comm B]
  apply mul_le_mul_of_nonneg_left _ (hardCore_pos G u hu X).le
  dsimp only
  rw [mul_sum]
  refine sum_le_sum fun i _ => ?_
  by_cases h : Available G X i
  · rw [dif_pos h,dif_pos h,mul_left_comm B]
    exact mul_le_mul_of_nonneg_left (ratio_log (hf X) (hf _) hB (hr X i h)).2 (hu i).le
  simp [h]

theorem log_increment {x y α : ℝ} (hx : 0 < x) (hy : 0 < y) :
    α*log (y^2) - α*log (x^2) = 2*α*log (y/x) := by
  rw [log_div hy.ne' hx.ne',log_pow,log_pow]
  push_cast
  ring

theorem cancellation (hu : ∀ i, 0 < u i) (hf : ∀ X, 0 < f X)
    (ht : Equation G u f t) {α : ℝ} (he : ∀ X, t X = α*log (f X ^ 2)) :
    K G u (birthGradient G f) =
      potential G u t (birthGradient G f) + 2*α*remainder G u f := by
  rw [bochner G u f hu,potential,remainder,Amp.mean_idx,Amp.mean_idx]
  unfold birthBilinear mean
  rw [mul_sum,← sum_add_distrib]
  refine sum_congr rfl fun X _ => ?_
  dsimp only
  rw [mul_left_comm (2*α),← mul_add]
  apply congrArg (hardCore G u X * ·)
  rw [Amp.Q,mul_sum,mul_sum,← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  by_cases h : Available G X i
  · simp only [dif_pos h,Amp.mass,birthGradient]
    rw [ht _,ht _]
    have hh : t (insertState G X i h) - t X =
        2*α * log (f (insertState G X i h) / f X) := by
      rw [he,he,log_increment (hf X) (hf _)]
    rw [show t (insertState G X i h) = 2*α * log (f (insertState G X i h) / f X) + t X
        by linarith]
    ring
  simp [h,Amp.mass,birthGradient]
end
end Transition.Relative
#print axioms Transition.Relative.remainder_bounds
#print axioms Transition.Relative.cancellation
