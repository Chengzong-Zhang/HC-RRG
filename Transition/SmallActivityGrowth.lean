import Transition.SmallActivityVariance
namespace Transition.Small
open P8Hardcore Finset Real
noncomputable section
open Classical
set_option maxHeartbeats 600000
variable {V : Type} [Fintype V] [Nonempty V] (G : SimpleGraph V) {z : ℝ}

/-- Common sites and coins also control the growth of Lipschitz constants
outside the contraction range. -/
theorem step_growth (hz : 0 < z) {d : ℕ} (hd : ∀ i, degreeInto G univ i ≤ d)
    {f : State G → ℝ} {r : ℝ} (hr : 0 ≤ r)
    (hf : ∀ X Y, |f X - f Y| ≤ r * occupationHamming G X Y) (X Y : State G) :
    |step (heatBath G z) f X - step (heatBath G z) f Y| ≤
      (1+d/(Fintype.card V:ℝ)) * r * occupationHamming G X Y := by
  let b := z/(1+z)
  have h0 : 0 ≤ b := by unfold b; positivity
  have h1 : b ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
  have hn : (0:ℝ) < Fintype.card V := Nat.cast_pos.mpr Fintype.card_pos
  calc
    _ ≤ r * jointStep G z (occupationHamming G) X Y := by
      rw [← joint_left G hz f X Y,← joint_right G hz f X Y]
      unfold jointStep
      rw [← sub_div,abs_div,abs_of_pos hn,← mul_div_assoc,← sum_sub_distrib,mul_sum]
      apply div_le_div_of_nonneg_right _ hn.le
      refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => ?_)
      let E := eraseState G X i
      let E' := eraseState G Y i
      let A := occupyIfAvailable G X i
      let A' := occupyIfAvailable G Y i
      change |(1-b)*f E + b*f A - ((1-b)*f E' + b*f A')| ≤
        r * ((1-b)*occupationHamming G E E' + b*occupationHamming G A A')
      rw [show (1-b)*f E + b*f A - ((1-b)*f E' + b*f A') =
        (1-b)*(f E-f E') + b*(f A-f A') by ring]
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul,abs_mul,abs_of_nonneg h0,abs_of_nonneg (sub_nonneg.mpr h1)]
      exact (add_le_add (mul_le_mul_of_nonneg_left (hf E E') (sub_nonneg.mpr h1))
        (mul_le_mul_of_nonneg_left (hf A A') h0)).trans_eq (by ring)
    _ ≤ r * ((1+d/(Fintype.card V:ℝ)) * occupationHamming G X Y) := by
      refine mul_le_mul_of_nonneg_left ((joint_hamming G hz hd X Y).trans ?_) hr
      apply mul_le_mul_of_nonneg_right
      · rw [sub_eq_add_neg,← neg_div]
        refine add_le_add le_rfl (div_le_div_of_nonneg_right ?_ hn.le)
        have h := mul_le_of_le_one_left (Nat.cast_nonneg d : (0:ℝ) ≤ d) h1
        change -(1-b*d) ≤ (d:ℝ)
        linarith
      · unfold occupationHamming
        exact sum_nonneg fun i _ => by unfold occupationMismatch; split <;> norm_num
    _ = _ := by ring

theorem move_scaled (hz : 0 < z) {f : State G → ℝ} {r : ℝ} (hr : 0 ≤ r)
    (hf : ∀ X Y, |f X - f Y| ≤ r * occupationHamming G X Y) (X : State G) :
    step (heatBath G z) (fun Y => (f Y - f X)^2) X ≤ r^2 := by
  rw [heatBath_step_eq G z hz]
  apply (div_le_iff₀ (Nat.cast_pos.mpr Fintype.card_pos)).mpr
  rw [mul_comm (r^2),show (Fintype.card V:ℝ) * r^2 = ∑ _ : V, r^2 by simp]
  apply sum_le_sum
  intro i _
  rw [site_step_eq_common_coin G z hz]
  have hb (Y : State G) (hY : ∀ j, j ≠ i → (j ∈ Y.val ↔ j ∈ X.val)) : (f Y - f X)^2 ≤ r^2 := by
    have h := (hf Y X).trans (mul_le_of_le_one_right hr (single_site G X Y i hY))
    simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) h 2
  have h0 : 0 ≤ z / (1+z) := by positivity
  have h2 : 0 ≤ 1 - z / (1+z) :=
    sub_nonneg.mpr ((div_le_one (by positivity)).mpr (by linarith))
  have he := hb (eraseState G X i) (fun _ hj => eraseState_mem_of_ne G X hj)
  have ho := hb (occupyIfAvailable G X i) (fun _ hj => occupyIfAvailable_mem_of_ne G X hj)
  linarith only [mul_le_mul_of_nonneg_left he h2,mul_le_mul_of_nonneg_left ho h0]

theorem variance_growth (hz : 0 < z) {d : ℕ} (hd : ∀ i, degreeInto G univ i ≤ d)
    {f : State G → ℝ} {r : ℝ} (hr : 0 ≤ r)
    (hf : ∀ X Y, |f X - f Y| ≤ r * occupationHamming G X Y) (t : ℕ) (X : State G) :
    variance ((evolve (heatBath G z))^[t] (pointMass X)) f ≤
      t * ((1 + d/(Fintype.card V:ℝ)) ^ t * r)^2 := by
  let a := 1 + d/(Fintype.card V:ℝ)
  have ha : 1 ≤ a := le_add_of_nonneg_right (by positivity)
  have ha0 := zero_le_one.trans ha
  obtain ⟨_,hk,_,_⟩ := thermal G hz
  induction t generalizing f r with
  | zero => simp [variance,mean,pointMass]
  | succ t ih =>
    have hq := time_prob hk t X
    rw [Function.iterate_succ_apply',variance_step hk hq,Nat.cast_succ,add_mul,one_mul]
    apply add_le_add
    · rw [pow_succ _ t,mul_assoc (_ ^ t)]
      exact ih (mul_nonneg ha0 hr) (step_growth G hz hd hr hf)
    · have he : mean ((evolve (heatBath G z))^[t] (pointMass X))
          (fun Y => variance (heatBath G z Y) f) ≤ r^2 := by
        refine le_trans ?_ (show (∑ Y, (evolve (heatBath G z))^[t] (pointMass X) Y) *
          r^2 = r^2 by rw [hq.2,one_mul]).le
        rw [sum_mul]
        exact sum_le_sum fun Y _ => mul_le_mul_of_nonneg_left
          ((variance_compare ⟨hk.1 Y,hk.2 Y⟩ f (f Y)).trans (move_scaled G hz hr hf Y)) (hq.1 Y)
      exact he.trans (pow_le_pow_left₀ hr (le_mul_of_one_le_left hr (one_le_pow₀ ha)) _)

theorem variance_exp (hz : 0 < z) {d : ℕ} (hd : ∀ i, degreeInto G univ i ≤ d)
    {f : State G → ℝ} (hf : unitLip G f) (t : ℕ) (X : State G) :
    variance ((evolve (heatBath G z))^[t] (pointMass X)) f ≤
      t * exp (2 * d * t / Fintype.card V) := by
  have h := variance_growth G hz hd (r:=1) zero_le_one
    (f:=f) (by simpa [unitLip] using hf) t X
  rw [mul_one] at h
  refine h.trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg t))
  rw [show (2:ℝ) * d * t / Fintype.card V =
      (2:ℕ)*(t * (d/(Fintype.card V:ℝ))) by push_cast; ring,
      Real.exp_nat_mul,Real.exp_nat_mul]
  exact pow_le_pow_left₀ (by positivity) (pow_le_pow_left₀ (by positivity)
    (by rw [add_comm]; exact Real.add_one_le_exp _) t) 2

end
end Transition.Small
