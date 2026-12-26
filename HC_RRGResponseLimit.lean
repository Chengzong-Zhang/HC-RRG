import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.Calculus.Rademacher
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

namespace HC_RRG.Response

open Filter MeasureTheory Set
open scoped Topology

noncomputable section

/-- Any positive excess of the clipped response would give a subsequence of
vanishing gaps along which the original response exceeds the prescribed bound. -/
theorem clippedExcess_tendsto {gap response : ℕ → ℝ} {w : ℝ} {cut : ℕ → ℝ}
    (active : ℕ → Prop) [DecidablePred active] (hw : 0 ≤ w)
    (hcut : Tendsto cut atTop atTop) (hgap : ∀ n, 0 ≤ gap n)
    (hsmall : ∀ n, active n → gap n ≤ Real.exp (-cut n))
    (hresponse : ∀ φ : ℕ → ℕ, StrictMono φ →
      Tendsto (gap ∘ φ) atTop (𝓝 0) →
      ∀ ε > 0, ∀ᶠ k in atTop, response (φ k) < w + ε) :
    Tendsto (fun n => max ((if active n then response n else 0) - w) 0) atTop (𝓝 0) := by
  apply Metric.tendsto_atTop.mpr
  intro ε hε
  by_contra h
  push_neg at h
  have hfrequent : ∃ᶠ n : ℕ in atTop,
      w + ε ≤ response n ∧ active n := by
    rw [frequently_atTop']
    intro n
    obtain ⟨m, hm, hexcess⟩ := h (n + 1)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (le_max_right _ _)] at hexcess
    have hval : ε ≤ (if active m then response m else 0) - w := by
      rcases le_max_iff.mp hexcess with hh | hh
      · exact hh
      · linarith
    by_cases ha : active m
    · rw [if_pos ha] at hval
      exact ⟨m, by omega, by linarith, ha⟩
    · rw [if_neg ha] at hval
      linarith
  obtain ⟨φ, hφ, hbad⟩ := extraction_of_frequently_atTop hfrequent
  have hdecay : Tendsto (fun n => Real.exp (-cut n)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_neg_atBot_iff.mpr hcut)
  have hzero : Tendsto (gap ∘ φ) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (hdecay.comp hφ.tendsto_atTop) (fun k => hgap (φ k))
      (fun k => hsmall (φ k) (hbad k).2)
  have hfalse := (hresponse φ hφ hzero ε hε).mono fun k hk => (not_lt_of_ge (hbad k).1) hk
  exact hfalse.exists.elim fun _ hn => hn

/-- Integrating the positive excess gives one vanishing error for every initial
subinterval of the response interval. -/
theorem clippedExcess_integral {B C : ℝ} (w : ℝ → ℝ)
    (f : ℕ → ℝ → ℝ)
    (hw : 0 ≤ᵐ[volume.restrict (Ioc 0 B)] w)
    (hfm : ∀ n, AEStronglyMeasurable (f n) (volume.restrict (Ioc 0 B)))
    (hwm : AEStronglyMeasurable w (volume.restrict (Ioc 0 B)))
    (hf : ∀ n, f n ≤ᵐ[volume.restrict (Ioc 0 B)] fun _ => C)
    (hC : 0 ≤ C)
    (hpoint : ∀ᵐ t ∂volume.restrict (Ioc 0 B),
      Tendsto (fun n => max (f n t - w t) 0) atTop (𝓝 0)) :
    Tendsto (fun n => ∫ t in Ioc 0 B, max (f n t - w t) 0) atTop (𝓝 0) ∧
      (IntegrableOn w (Ioc 0 B) → ∀ n b, b ≤ B →
        IntegrableOn (f n) (Ioc 0 b) →
        (∫ t in Ioc 0 b, f n t) ≤
          (∫ t in Ioc 0 b, w t) + ∫ t in Ioc 0 B, max (f n t - w t) 0) := by
  let e (n : ℕ) (t : ℝ) := max (f n t - w t) 0
  have hm (n : ℕ) : AEStronglyMeasurable (e n) (volume.restrict (Ioc 0 B)) :=
    (((hfm n).sub hwm).aemeasurable.max aemeasurable_const).aestronglyMeasurable
  have hb (n : ℕ) : ∀ᵐ t ∂volume.restrict (Ioc 0 B), ‖e n t‖ ≤ C := by
    filter_upwards [hf n, hw] with t ht hwt
    change 0 ≤ w t at hwt
    rw [Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _)]
    exact max_le (by linarith) hC
  have hi (n : ℕ) : IntegrableOn (e n) (Ioc 0 B) :=
    (integrable_const C).mono' (hm n) (hb n)
  constructor
  · simpa only [integral_zero] using
      tendsto_integral_of_dominated_convergence (fun _ => C) hm
        (integrable_const C) hb hpoint
  intro hwi n b hbB hfi
  have hsub : Ioc (0 : ℝ) b ⊆ Ioc 0 B := Ioc_subset_Ioc_right hbB
  have hwe := hwi.mono_set hsub
  have he := (hi n).mono_set hsub
  calc
    _ ≤ ∫ t in Ioc 0 b, w t + e n t :=
      integral_mono hfi (hwe.add he) fun t => by
        have := le_max_left (f n t - w t) 0
        change f n t ≤ w t + max (f n t - w t) 0
        linarith
    _ = (∫ t in Ioc 0 b, w t) + ∫ t in Ioc 0 b, e n t := integral_add hwe he
    _ ≤ _ := add_le_add_left
      (setIntegral_mono_set (hi n)
        (Eventually.of_forall fun t => le_max_right (f n t - w t) 0)
        (Eventually.of_forall hsub)) _

open intervalIntegral in
/-- Integrating the derivative of a real Lipschitz function recovers its
increment. Difference quotients are dominated by its Lipschitz constant. -/
theorem integral_deriv_lipschitz {K : NNReal} {f : ℝ → ℝ}
    (hf : LipschitzWith K f) (a b : ℝ) :
    (∫ x in a..b, deriv f x) = f b - f a := by
  let q (h x : ℝ) := (f (x + h) - f x) / h
  have hdct : Tendsto (fun h => ∫ x in a..b, q h x) (𝓝[≠] (0 : ℝ))
      (𝓝 (∫ x in a..b, deriv f x)) := by
    apply intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun _ => (K : ℝ))
    · apply Eventually.of_forall
      intro h
      exact (((hf.continuous.comp (continuous_id.add continuous_const)).sub
        hf.continuous).div_const h).aestronglyMeasurable
    · apply Eventually.of_forall
      intro h
      apply Eventually.of_forall
      intro x _
      have hl := hf.dist_le_mul (x + h) x
      rw [Real.dist_eq, Real.dist_eq, add_sub_cancel_left] at hl
      simp only [q, Real.norm_eq_abs, abs_div]
      by_cases hz : h = 0
      · simp [hz]
      exact (div_le_iff₀ (abs_pos.mpr hz)).mpr hl
    · exact intervalIntegrable_const
    · filter_upwards [hf.ae_differentiableAt_real] with x hx _
      simpa only [q, smul_eq_mul, div_eq_mul_inv, mul_comm] using hx.hasDerivAt.tendsto_slope_zero
  let F (x : ℝ) := ∫ t in a..x, f t
  have hF (x : ℝ) : HasDerivAt F (f x) x :=
    integral_hasDerivAt_right (hf.continuous.intervalIntegrable a x)
      (hf.continuous.stronglyMeasurableAtFilter volume (𝓝 x)) hf.continuous.continuousAt
  have hlimit : Tendsto (fun h => (F (b + h) - F b) / h - (F (a + h) - F a) / h)
      (𝓝[≠] (0 : ℝ)) (𝓝 (f b - f a)) := by
    simpa only [smul_eq_mul, div_eq_mul_inv, mul_comm] using
      (hF b).tendsto_slope_zero.sub (hF a).tendsto_slope_zero
  have heq (h : ℝ) :
      (F (b + h) - F b) / h - (F (a + h) - F a) / h = ∫ x in a..b, q h x := by
    unfold q
    have hcont : Continuous (fun x => f (x + h)) :=
      hf.continuous.comp (continuous_id.add continuous_const)
    rw [intervalIntegral.integral_div, intervalIntegral.integral_sub
      (hcont.intervalIntegrable a b)
      (hf.continuous.intervalIntegrable a b), integral_comp_add_right, ← sub_div]
    apply congrArg (· / h)
    unfold F
    have hshift := integral_interval_sub_interval_comm'
      (hf.continuous.intervalIntegrable (μ := volume) (a + h) (b + h))
      (hf.continuous.intervalIntegrable a b) (hf.continuous.intervalIntegrable (a + h) a)
    rw [hshift, ← integral_interval_sub_left
      (hf.continuous.intervalIntegrable (μ := volume) a (b + h))
      (hf.continuous.intervalIntegrable a b),
      ← integral_interval_sub_left
        (hf.continuous.intervalIntegrable (μ := volume) a (a + h))
        (hf.continuous.intervalIntegrable a a)]
    rw [integral_same, sub_zero]
  exact tendsto_nhds_unique hdct (hlimit.congr heq)

end
end HC_RRG.Response

#print axioms HC_RRG.Response.clippedExcess_tendsto
#print axioms HC_RRG.Response.clippedExcess_integral
#print axioms HC_RRG.Response.integral_deriv_lipschitz
