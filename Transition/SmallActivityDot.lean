import Transition.SmallActivityAmplitude
namespace Transition.Amp
open P8Hardcore Finset Real
noncomputable section
open Classical
set_option maxHeartbeats 800000

variable {W x y : ℝ} {S : Finset ℤ}

theorem coeff_unit (h : pair (index W x) ⊆ S) :
    ∑ k ∈ S, (x*coeff W x k)^2 = x^2 := by
  simp only [coeff,mul_pow,← mul_sum,unit _ h,mul_one]

theorem dot_identity (hx : pair (index W x) ⊆ S) (hy : pair (index W y) ⊆ S) :
    2 * (∑ k ∈ S, x*coeff W x k*(y*coeff W y k)) =
      2*(x*y) - (x*y) * ∑ k ∈ S, (coeff W x k - coeff W y k)^2 := by
  have h := unit _ hx
  have h' := unit _ hy
  change ∑ k ∈ S, (coeff W x k)^2 = 1 at h
  change ∑ k ∈ S, (coeff W y k)^2 = 1 at h'
  rw [show 2*(x*y) = x*y*(∑ k ∈ S, (coeff W x k)^2) + x*y*(∑ k ∈ S, (coeff W y k)^2)
    by rw [h,h']; ring]
  simp only [mul_sum,← sum_add_distrib,← sum_sub_distrib]
  exact sum_congr rfl fun k _ => by ring

theorem dot_bound (hx : pair (index W x) ⊆ S) (hy : pair (index W y) ⊆ S) :
    (∑ k ∈ S, x*coeff W x k*(y*coeff W y k)) ≤ x*y + penalty W*(x^2+y^2) := by
  have h := (mul_le_mul_of_nonneg_right (neg_le_abs (x*y))
    (sum_nonneg (s:=S) (fun k _ => sq_nonneg (coeff W x k - coeff W y k)))).trans
      (coeff_cost W x y hx hy)
  have hp : 0 ≤ penalty W := by unfold penalty; positivity
  linarith [dot_identity hx hy,mul_nonneg hp (sq_nonneg (x+y))]

theorem kinetic_bound (hx : pair (index W x) ⊆ S) (hy : pair (index W y) ⊆ S) :
    (∑ k ∈ S, (x*coeff W x k - y*coeff W y k)^2) ≤ (1+penalty W)*(x-y)^2 := by
  have h := (mul_le_mul_of_nonneg_right (le_abs_self (x*y))
    (sum_nonneg (s:=S) (fun k _ => sq_nonneg (coeff W x k - coeff W y k)))).trans
      (coeff_cost W x y hx hy)
  have he : (∑ k ∈ S, (x*coeff W x k - y*coeff W y k)^2) =
      (∑ k ∈ S, (x*coeff W x k)^2) + (∑ k ∈ S, (y*coeff W y k)^2) -
        2 * (∑ k ∈ S, x*coeff W x k*(y*coeff W y k)) := by
    simp only [mul_sum,← sum_add_distrib,← sum_sub_distrib]
    exact sum_congr rfl fun k _ => by ring
  rw [he,coeff_unit hx,coeff_unit hy,dot_identity hx hy]
  linarith
end
end Transition.Amp
#print axioms Transition.Amp.dot_bound
#print axioms Transition.Amp.kinetic_bound
