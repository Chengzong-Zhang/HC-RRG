import Transition.GeometryRoots
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
namespace Transition
noncomputable section
open Real Filter Set MeasureTheory
open scoped Topology

variable {d : ℕ} {s b x l r : ℝ}

theorem density_lip (d : ℕ) (s x : ℝ) :
    LipschitzWith (Real.nnabs (1+|s|)) (fun t => density d s t x) := by
  have hd (t : ℝ) := (slope_b_deriv d s x t).neg
  apply LipschitzWith.max_const _ 0
  apply lipschitzWith_of_nnnorm_deriv_le (fun t => (hd t).differentiableAt)
  intro t
  rw [(hd t).deriv,← NNReal.coe_le_coe,coe_nnnorm,Real.norm_eq_abs,
    abs_neg,Real.coe_nnabs,abs_of_nonneg (by positivity : (0:ℝ) ≤ 1+|s|)]
  unfold slopeB
  apply (abs_sub _ _).trans
  rw [abs_one,abs_mul,abs_of_pos (logisticD_bounds _).1]
  exact add_le_add le_rfl (mul_le_of_le_one_right (abs_nonneg _) (by linarith [(logisticD_bounds (t-x)).2]))

theorem density_deriv (hr : ValleyRoots d s b l r) (hx : x ∈ Ioc (0:ℝ) 0.09)
    (hl : x ≠ l) (hu : x ≠ r) :
    HasDerivAt (fun t => density d s t x) ((Ioo l r).indicator (fun y => -slopeB s y b) x) b := by
  have hd := slope_b_deriv d s x b
  by_cases h : x ∈ Ioo l r
  · rw [indicator_of_mem h]
    apply hd.neg.congr_of_eventuallyEq
    filter_upwards [hd.continuousAt.eventually (gt_mem_nhds (hr.neg x h))] with y hy
    exact max_eq_left (neg_nonneg.mpr (le_of_lt hy))
  have he := hr.pos x hx (by by_contra! hn; exact h ⟨lt_of_le_of_ne hn.1 hl.symm,lt_of_le_of_ne hn.2 hu⟩)
  rw [indicator_of_not_mem h]
  apply (hasDerivAt_const b (0:ℝ)).congr_of_eventuallyEq
  filter_upwards [hd.continuousAt.eventually (lt_mem_nhds he)] with y hy
  exact max_eq_right (neg_nonpos.mpr (le_of_lt hy))

theorem width_integrand (hr : ValleyRoots d s b l r) :
    HasDerivAt (barrier d s) (∫ x in l..r, -slopeB s x b) b := by
  let μ := volume.restrict (Ioc (0:ℝ) 0.09)
  let f := fun x => -slopeB s x b
  have hf : Continuous f := continuous_const.sub
    (continuous_const.mul (logisticD_cont.comp (continuous_const.sub continuous_id))) |>.neg
  have hm : AEStronglyMeasurable ((Ioo l r).indicator f) μ :=
    hf.aestronglyMeasurable.indicator measurableSet_Ioo
  have hh : ∀ᵐ x ∂μ, HasDerivAt (fun t => density d s t x) ((Ioo l r).indicator f x) b := by
    have ha (z : ℝ) : ∀ᵐ x ∂μ, x ≠ z := by
      apply ae_restrict_of_ae
      simp [ae_iff]
    filter_upwards [ha l,ha r,ae_restrict_mem (μ := volume)
      (measurableSet_Ioc (a := (0:ℝ)) (b := 0.09))] with x hx hy hz
    exact density_deriv hr hz hx hy
  have hi : Integrable (fun _ : ℝ => 1+|s|) μ :=
    integrableOn_const.mpr (Or.inr (by simp))
  have ht := (hasDerivAt_integral_of_dominated_loc_of_lip (F := density d s)
    (by norm_num : (0:ℝ) < 1) (Eventually.of_forall fun t =>
      (density_measurable d s t).aestronglyMeasurable)
    (density_integrable d s b).1 hm
    (Eventually.of_forall fun x => (density_lip d s x).lipschitzOnWith) hi hh).2
  have hs : Ioo l r ⊆ Ioc (0:ℝ) 0.09 := fun _ hx => ⟨hr.lo.trans hx.1,(hx.2.trans hr.hi).le⟩
  unfold μ at ht
  rw [integral_indicator measurableSet_Ioo,Measure.restrict_restrict measurableSet_Ioo,
    inter_eq_self_of_subset_left hs] at ht
  have he : barrier d s = (fun t => ∫ x in Ioc (0:ℝ) 0.09, density d s t x) := by
    funext t
    exact intervalIntegral.integral_of_le (by norm_num)
  rw [he,intervalIntegral.integral_of_le hr.lr.le,integral_Ioc_eq_integral_Ioo]
  exact ht

end
end Transition
