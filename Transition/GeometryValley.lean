import Transition.GeometryWindow
namespace Transition
noncomputable section
open Real Filter Set
open scoped Topology

variable {d : ℕ} {s b a v w x : ℝ}

theorem slopeX_neg (hl : 100000000 ≤ L d) (hs : 0 < s) (ht : s ≤ 2*L d)
    (b : ℝ) (hx : 0 < x) (hu : x ≤ 1/L d) : slopeX s x b < 0 := by
  have hi := inv_anti₀ hx hu
  rw [inv_div,div_one] at hi
  unfold slopeX
  linarith [mul_le_mul_of_nonneg_left (logisticD_bounds (b-x)).2 hs.le]

theorem slopeX_pos (hl : 100000000 ≤ L d) (hs : 1.99 * L d ≤ s)
    (hb : 0 ≤ b) (hb' : b ≤ 0.1) (hx : 4/L d ≤ x) (hu : x ≤ 0.09) :
    0 < slopeX s x b := by
  have hL : 0 < L d := by linarith
  have hp : 0 < 4/L d := by positivity
  have ht := inv_anti₀ hp hx
  rw [inv_div] at ht
  have hd := logisticD_lower (x := b-x) (by linarith) (by linarith)
  unfold slopeX
  linarith [mul_le_mul_of_nonneg_left hd (by linarith : 0 ≤ s)]

theorem slopeX_strict (hl : 100000000 ≤ L d) (hs : 0 < s) (ht : s ≤ 2*L d)
    (b : ℝ) : StrictMonoOn (fun x => slopeX s x b) (Icc (1/L d) (4/L d)) := by
  have hL : 0 < L d := by linarith
  have hp : 0 < 1/L d := by positivity
  apply strictMonoOn_of_hasDerivWithinAt_pos
    (f' := fun x => 1/x^2 - s * logisticDD (b-x)) (convex_Icc _ _)
  · exact fun x hx => (slope_xx_deriv s b (hp.trans_le hx.1)).continuousAt.continuousWithinAt
  · exact fun x hx => (slope_xx_deriv s b (hp.trans_le (interior_subset hx).1)).hasDerivWithinAt
  intro x hx
  obtain ⟨hx₁,hx₂⟩ := interior_subset hx
  have hi := inv_anti₀ (hp.trans_le hx₁) hx₂
  rw [inv_div] at hi
  have hd := mul_le_mul_of_nonneg_left (abs_le.mp (logisticDD_bound (b-x))).2 hs.le
  rw [one_div,← inv_pow]
  nlinarith [pow_le_pow_left₀ (by positivity) hi 2]

structure Valley (d : ℕ) (s b m : ℝ) : Prop where
  mp : 0 < m
  mu : m < 0.09
  left : StrictAntiOn (fun x => slope d s x b) (Ioc 0 m)
  right : StrictMonoOn (fun x => slope d s x b) (Icc m 0.09)

theorem valley_exists (hd : 0 < d) (hl : 100000000 ≤ L d) (hs : Scale d s)
    (hb : 0 ≤ b) (hu : b ≤ 0.1) : ∃ m, Valley d s b m := by
  obtain ⟨hlo,hhi,_⟩ := scale_sandwich hd hl hs
  have hL : 0 < L d := by linarith
  have hp : 0 < 1/L d := by positivity
  have he : 1/L d ≤ 4/L d := div_le_div_of_nonneg_right (by norm_num) hL.le
  have h4 : 4/L d < 0.09 := (div_lt_iff₀ hL).mpr (by linarith)
  have ha := slopeX_neg hl hs.1 hhi b hp le_rfl
  have ht := slopeX_pos hl hlo hb hu le_rfl h4.le
  have hc : ContinuousOn (fun x => slopeX s x b) (Icc (1/L d) (4/L d)) :=
    fun x hx => (slope_xx_deriv s b (hp.trans_le hx.1)).continuousAt.continuousWithinAt
  obtain ⟨m,hm,hz⟩ := intermediate_value_Icc he hc
    (show (0:ℝ) ∈ Icc (slopeX s (1/L d) b) (slopeX s (4/L d) b) from ⟨ha.le,ht.le⟩)
  have hm0 := hp.trans_le hm.1
  have hmu := hm.2.trans_lt h4
  have hinc := slopeX_strict hl hs.1 hhi b
  refine ⟨m,hm0,hmu,?_,?_⟩
  · apply strictAntiOn_of_hasDerivWithinAt_neg (f' := fun x => slopeX s x b) (convex_Ioc _ _)
    · exact fun x hx => (slope_x_deriv d s b hx.1).continuousAt.continuousWithinAt
    · exact fun x hx => (slope_x_deriv d s b (interior_subset hx).1).hasDerivWithinAt
    intro x hx
    rw [interior_Ioc] at hx
    rcases le_total x (1/L d) with h|h
    · exact slopeX_neg hl hs.1 hhi b hx.1 h
    exact (hinc ⟨h,hx.2.le.trans hm.2⟩ hm hx.2).trans_eq hz
  · apply strictMonoOn_of_hasDerivWithinAt_pos (f' := fun x => slopeX s x b) (convex_Icc _ _)
    · exact fun x hx => (slope_x_deriv d s b (hm0.trans_le hx.1)).continuousAt.continuousWithinAt
    · exact fun x hx => (slope_x_deriv d s b (hm0.trans_le (interior_subset hx).1)).hasDerivWithinAt
    intro x hx
    rw [interior_Icc] at hx
    rcases le_total (4/L d) x with h|h
    · exact slopeX_pos hl hlo hb hu h hx.2.le
    exact hz.symm.trans_lt (hinc hm ⟨hm.1.trans hx.1.le,h⟩ hx.1)

end
end Transition
