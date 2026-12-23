import Transition.RayleighMinimum
import Transition.Envelope

namespace Transition
noncomputable section
open Classical P8Hardcore
variable {V : Type} [Fintype V] (G : SimpleGraph V)

def stateSize (x : State G) : ℝ := x.val.card

def gradientWeight (f : State G → ℝ) (x : State G) : ℝ :=
  ∑ i, if h : Available G x i then (f (insertState G x i h)-f x)^2 else 0

theorem gradientWeight_nonneg (f : State G → ℝ) (x : State G) :
    0 ≤ gradientWeight G f x := by
  exact Finset.sum_nonneg fun i _ => by split; exact sq_nonneg _; exact le_rfl

theorem weight_exp (b : ℝ) (x : State G) :
    weight G (fun _ => Real.exp b) x = Real.exp (b*stateSize G x) := by
  rw [weight, Finset.prod_const, ← Real.exp_nat_mul, mul_comm]
  rfl

theorem partition_tilt (b : ℝ) :
    partition G (fun _ => Real.exp b) = tilt (stateSize G) (fun _ => 1) b := by
  simp only [partition, weight_exp, tilt, mul_one]

theorem mean_tilt (f : State G → ℝ) (b : ℝ) :
    mean (hardCore G (fun _ => Real.exp b)) f =
      tilt (stateSize G) f b / tilt (stateSize G) (fun _ => 1) b := by
  simp only [mean,hardCore,weight_exp,partition_tilt,div_mul_eq_mul_div,← Finset.sum_div,tilt]

theorem partition_tilt_pos (b : ℝ) :
    0 < tilt (stateSize G) (fun _ => 1) b := by
  rw [← partition_tilt]
  exact partition_pos G _ fun _ => Real.exp_nonneg b

theorem spread_variance (f : State G → ℝ) (b : ℝ) :
    spread (stateSize G) f b =
      tilt (stateSize G) (fun _ => 1) b * variance (hardCore G (fun _ => Real.exp b)) f := by
  rw [variance,mean_tilt]
  have h := complete_square f b
    (tilt (stateSize G) f b / tilt (stateSize G) (fun _ => 1) b)
    (partition_tilt_pos G b)
  rw [sub_self,zero_pow (by decide : (2:ℕ) ≠ 0),mul_zero,add_zero] at h
  rw [← h, mul_div_cancel₀ _ (partition_tilt_pos G b).ne',mean_tilt]

theorem birth_tilt (f : State G → ℝ) (b : ℝ) :
    birthEnergy G (fun _ => Real.exp b) f =
      Real.exp b * tilt (stateSize G) (gradientWeight G f) b /
        tilt (stateSize G) (fun _ => 1) b := by
  have h (x : State G) :
      (∑ i, if h : Available G x i then Real.exp b * (f (insertState G x i h)-f x)^2 else 0) =
        Real.exp b * gradientWeight G f x := by
    rw [gradientWeight, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by split <;> simp_all
  unfold birthEnergy
  rw [show (∑ x, hardCore G (fun _ => Real.exp b) x *
      ∑ i, if h : Available G x i then Real.exp b * (f (insertState G x i h)-f x)^2 else 0) =
      Real.exp b * mean (hardCore G (fun _ => Real.exp b)) (gradientWeight G f) by
    simp only [h,mean,Finset.mul_sum,mul_left_comm (Real.exp b)]]
  rw [mean_tilt,mul_div_assoc]

theorem gradient_tilt_pos (f : State G → ℝ) (b : ℝ) (h : ∃ x y, f x ≠ f y) :
    0 < tilt (stateSize G) (gradientWeight G f) b := by
  have hb : 0 < birthEnergy G (fun _ => Real.exp b) f := by
    refine lt_of_le_of_ne (birthEnergy_nonneg G _ (fun _ => Real.exp_pos _) f) ?_
    intro h₀
    obtain ⟨x,y,hxy⟩ := h
    exact hxy (by rw [birthEnergy_eq_zero_constant G _ (fun _ => Real.exp_pos _) f h₀.symm])
  rw [birth_tilt] at hb
  by_contra! hneg
  exact (not_le_of_gt hb) (div_nonpos_of_nonpos_of_nonneg
    (mul_nonpos_of_nonneg_of_nonpos (Real.exp_nonneg _) hneg) (partition_tilt_pos G b).le)

end
end Transition
