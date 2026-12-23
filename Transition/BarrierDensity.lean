import Transition.GeometryExpansion
namespace Transition
noncomputable section
open Real Filter Set MeasureTheory
open scoped Topology

def barrierSpeed (d : ℕ) (s t x : ℝ) := if slope d s x t < 0 then -slopeB s x t else 0

def integralWidth (d : ℕ) (s b : ℝ) := ∫ x in (0:ℝ)..0.09, barrierSpeed d s b x

variable {d : ℕ} {s b x : ℝ}

theorem slope_ae (hd : 0 < d) (hl : 100000000 ≤ L d) (hs : Scale d s)
    (hb : b ∈ Icc (0:ℝ) 0.1) :
    ∀ᵐ x ∂volume.restrict (Ioc (0:ℝ) 0.09), slope d s x b ≠ 0 := by
  obtain ⟨m,hm⟩ := valley_exists hd hl hs hb.1 hb.2
  let A := {x ∈ Ioc 0 m | slope d s x b = 0}
  let B := {x ∈ Icc m 0.09 | slope d s x b = 0}
  have ha : A.Subsingleton := fun _ h _ k => hm.left.injOn h.1 k.1 (h.2.trans k.2.symm)
  have hc : B.Subsingleton := fun _ h _ k => hm.right.injOn h.1 k.1 (h.2.trans k.2.symm)
  have h0 : ∀ᵐ x ∂volume, x ∉ A ∪ B := by
    rw [ae_iff]
    simpa only [not_not,setOf_mem_eq] using (ha.finite.union hc.finite).measure_zero volume
  filter_upwards [ae_restrict_of_ae h0,ae_restrict_mem measurableSet_Ioc] with y hy hm e
  apply hy
  rcases le_total y m with h|h
  · exact Or.inl ⟨⟨hm.1,h⟩,e⟩
  · exact Or.inr ⟨⟨h,hm.2⟩,e⟩

theorem speed_measurable (d : ℕ) (s t : ℝ) : Measurable (barrierSpeed d s t) := by
  have h : Measurable (fun x => slope d s x t) := by unfold slope Transition.h; fun_prop
  have h' : Continuous (fun x => -slopeB s x t) :=
    (continuous_const.sub (continuous_const.mul
      (logisticD_cont.comp (continuous_const.sub continuous_id)))).neg
  exact Measurable.ite (measurableSet_lt h measurable_const) h'.measurable measurable_const

theorem speed_bound (d : ℕ) (s t x : ℝ) : ‖barrierSpeed d s t x‖ ≤ 1+|s| := by
  unfold barrierSpeed
  split
  · rw [Real.norm_eq_abs,abs_neg,slopeB]
    apply (abs_sub _ _).trans
    rw [abs_one,abs_mul,abs_of_pos (logisticD_bounds _).1]
    exact add_le_add le_rfl (mul_le_of_le_one_right (abs_nonneg _)
      (by linarith [(logisticD_bounds (t-x)).2]))
  · rw [norm_zero]; positivity

theorem speed_deriv (h : slope d s x b ≠ 0) :
    HasDerivAt (fun t => density d s t x) (barrierSpeed d s b x) b ∧
    ContinuousAt (fun t => barrierSpeed d s t x) b := by
  have hd := slope_b_deriv d s x b
  rcases lt_or_gt_of_ne h with h|h
  · have he := hd.continuousAt.eventually (gt_mem_nhds h)
    constructor
    · rw [barrierSpeed,if_pos h]
      apply hd.neg.congr_of_eventuallyEq
      exact he.mono fun _ hy => max_eq_left (neg_nonneg.mpr (le_of_lt hy))
    · exact (slope_bb_deriv s x b).neg.continuousAt.congr
        (he.mono fun _ hy => (if_pos hy).symm)
  · have he := hd.continuousAt.eventually (lt_mem_nhds h)
    constructor
    · rw [barrierSpeed,if_neg (not_lt_of_ge h.le)]
      apply (hasDerivAt_const b (0:ℝ)).congr_of_eventuallyEq
      exact he.mono fun _ hy => max_eq_right (neg_nonpos.mpr (le_of_lt hy))
    · exact (continuousAt_const (y := (0:ℝ))).congr
        (he.mono fun _ hy => (if_neg (not_lt_of_ge (le_of_lt hy))).symm)

theorem integrated_speed (hd : 0 < d) (hl : 100000000 ≤ L d) (hs : Scale d s)
    (hb : b ∈ Icc (0:ℝ) 0.1) :
    HasDerivAt (barrier d s) (integralWidth d s b) b ∧ ContinuousAt (integralWidth d s) b := by
  let μ := volume.restrict (Ioc (0:ℝ) 0.09)
  have he := slope_ae hd hl hs hb
  have hm (t : ℝ) : AEStronglyMeasurable (barrierSpeed d s t) μ :=
    (speed_measurable d s t).aestronglyMeasurable
  have hi : Integrable (fun _ : ℝ => 1+|s|) μ :=
    integrableOn_const.mpr (Or.inr (by simp))
  have hw : integralWidth d s = fun t => ∫ x, barrierSpeed d s t x ∂μ := by
    funext t
    exact intervalIntegral.integral_of_le (by norm_num)
  rw [hw]
  constructor
  · have h : barrier d s = (fun t => ∫ x, density d s t x ∂μ) := by
      funext t
      exact intervalIntegral.integral_of_le (by norm_num)
    rw [h]
    exact (hasDerivAt_integral_of_dominated_loc_of_lip (F := density d s)
      (by norm_num : (0:ℝ)<1) (Eventually.of_forall fun t =>
        (density_measurable d s t).aestronglyMeasurable)
      (density_integrable d s b).1 (hm b)
      (Eventually.of_forall fun x => (density_lip d s x).lipschitzOnWith) hi
      (he.mono fun _ hy => (speed_deriv hy).1)).2
  · exact continuousAt_of_dominated (F := barrierSpeed d s) (Eventually.of_forall hm)
      (Eventually.of_forall fun t => Eventually.of_forall fun x => speed_bound d s t x)
      hi (he.mono fun _ hy => (speed_deriv hy).2)

end
end Transition
