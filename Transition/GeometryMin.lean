import Transition.GeometryDiff
import Mathlib.Analysis.Calculus.LocalExtr.Basic

namespace Transition
noncomputable section
open Real Filter Set
open scoped Topology

variable {d : ℕ} {s b a : ℝ}

theorem logisticD_lower {x : ℝ} (hl : -0.1 ≤ x) (hu : x ≤ 0.1) :
    0.2 ≤ logisticD x := by
  have h1 : 0.4 ≤ h x := by
    unfold h
    rw [le_div_iff₀ (by positivity)]
    linarith [Real.add_one_le_exp x]
  have h2 : h x ≤ 0.6 := by
    unfold h
    rw [div_le_iff₀ (by positivity)]
    have he : exp x ≤ 1.5 := by
      have ht := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (-x)) (exp_pos x).le
      rw [← Real.exp_add,add_neg_cancel,exp_zero] at ht
      nlinarith [exp_pos x]
    linarith
  unfold logisticD
  nlinarith

theorem slope_right (hl : 100000000 ≤ L d) (hs : 1.99 * L d ≤ s)
    (hb : 0 ≤ b) (hb' : b ≤ 0.1) :
    MonotoneOn (fun x => slope d s x b) (Icc (4/L d) 0.09) := by
  have hL : 0 < L d := by linarith
  have hp : 0 < 4/L d := by positivity
  apply monotoneOn_of_hasDerivWithinAt_nonneg (f' := fun x => slopeX s x b) (convex_Icc _ _)
  · exact fun x hx => (slope_x_deriv d s b (hp.trans_le hx.1)).continuousAt.continuousWithinAt
  · exact fun x hx => (slope_x_deriv d s b (hp.trans_le (interior_subset hx).1)).hasDerivWithinAt
  intro x hx
  obtain ⟨hx₁,hx₂⟩ := interior_subset hx
  have ht := inv_anti₀ hp hx₁
  rw [inv_div] at ht
  have hd := logisticD_lower (x := b-x) (by linarith [hp.trans_le hx₁]) (by linarith [hp.trans_le hx₁])
  unfold slopeX
  linarith [mul_le_mul_of_nonneg_left hd (by linarith : 0 ≤ s)]

theorem slope_left (hl : 100000000 ≤ L d) (hs : 0 < s) (ht : s ≤ 2 * L d) (b : ℝ) :
    AntitoneOn (fun x => slope d s x b) (Ioc 0 (1/L d)) := by
  have hL : 0 < L d := by linarith
  apply antitoneOn_of_hasDerivWithinAt_nonpos (f' := fun x => slopeX s x b) (convex_Ioc _ _)
  · exact fun x hx => (slope_x_deriv d s b hx.1).continuousAt.continuousWithinAt
  · exact fun x hx => (slope_x_deriv d s b (interior_subset hx).1).hasDerivWithinAt
  intro x hx
  obtain ⟨hx₁,hx₂⟩ := interior_subset hx
  have hi := inv_anti₀ hx₁ hx₂
  rw [inv_div,div_one] at hi
  unfold slopeX
  linarith [mul_le_mul_of_nonneg_left (logisticD_bounds (b-x)).2 hs.le]

theorem turn_nonneg (hl : 100000000 ≤ L d) (hs : 1.99 * L d ≤ s) (ht : s ≤ 2 * L d)
    (hb : Turn d s b) {x : ℝ} (hx : x ∈ Ioc (0:ℝ) 0.09) : 0 ≤ slope d s x b := by
  have hL : 0 < L d := by linarith
  have hy : 1/L d ≤ 4/L d := div_le_div_of_nonneg_right (by norm_num) hL.le
  rcases le_total x (1/L d) with h|h
  · exact (hb.2.2.1 _ ⟨le_rfl,hy⟩).trans ((slope_left hl (by linarith : 0 < s) ht b)
      ⟨hx.1,h⟩ ⟨by positivity,le_rfl⟩ h)
  rcases le_total x (4/L d) with h'|h'
  · exact hb.2.2.1 _ ⟨h,h'⟩
  have hu : b ≤ 0.1 := by linarith [hb.2.1,Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<1.05)]
  exact (hb.2.2.1 _ ⟨hy,le_rfl⟩).trans ((slope_right hl hs hb.1.le hu)
    ⟨le_rfl,h'.trans hx.2⟩ ⟨h',hx.2⟩ h')

theorem turn_stationary (hl : 100000000 ≤ L d) (hs : 1.99 * L d ≤ s) (ht : s ≤ 2 * L d)
    (hb : Turn d s b) (ha : a ∈ Icc (1/L d) (4/L d)) (hz : slope d s a b = 0) :
    slopeX s a b = 0 := by
  have hL : 0 < L d := by linarith
  have ha' : 0 < a := (by positivity : 0 < 1/L d).trans_le ha.1
  have hu := ha.2.trans_lt ((div_lt_iff₀ hL).mpr (by linarith) : 4/L d < 0.09)
  have hm : IsLocalMin (fun x => slope d s x b) a := by
    filter_upwards [Ioo_mem_nhds ha' hu] with y hy
    exact hz.le.trans (turn_nonneg hl hs ht hb ⟨hy.1,hy.2.le⟩)
  exact hm.hasDerivAt_eq_zero (slope_x_deriv d s b ha')

end
end Transition
