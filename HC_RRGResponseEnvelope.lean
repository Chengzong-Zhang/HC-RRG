import HC_RRGResponseLimit
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.Analysis.Calculus.LocalExtr.Basic

namespace HC_RRG.Response

open Filter MeasureTheory Set intervalIntegral
open scoped Topology

noncomputable section

theorem deriv_clip {J : ℝ → ℝ} (hJ : Continuous J) (c t : ℝ) :
    deriv (fun x => max (J x - c) 0) t = if c < J t then deriv J t else 0 := by
  by_cases h : c < J t
  · rw [if_pos h]
    have hEq : (fun x => max (J x - c) 0) =ᶠ[𝓝 t] fun x => J x - c := by
      have ht : Tendsto J (𝓝 t) (𝓝 (J t)) := hJ.continuousAt
      filter_upwards [tendsto_const_nhds.eventually_lt ht h] with x hx
      exact max_eq_left (sub_nonneg.mpr hx.le)
    rw [hEq.deriv_eq, deriv_sub_const]
  · rw [if_neg h]
    apply IsLocalMin.deriv_eq_zero
    apply Eventually.of_forall
    intro x
    change max (J t - c) 0 ≤ max (J x - c) 0
    rw [max_eq_right (sub_nonpos.mpr (le_of_not_gt h))]
    exact le_max_right _ _

/-- Uniform initial-interval comparison for a sequence of normalized log gaps.
The cutoff may be any positive scale tending to zero whose product with the
normalization tends to infinity. -/
theorem logGap_response_envelope {B : ℝ} {K : NNReal}
    {N cut : ℕ → ℝ} (hN : ∀ n, 0 < N n) (hc : ∀ n, 0 ≤ cut n)
    (hcut : Tendsto cut atTop (𝓝 0))
    (hscale : Tendsto (fun n => N n * cut n) atTop atTop)
    (J : ℕ → ℝ → ℝ) (hlip : ∀ n, LipschitzWith K (J n))
    (hzero : Tendsto (fun n => max (J n 0) 0) atTop (𝓝 0))
    (w : ℝ → ℝ) (hwi : IntegrableOn w (Ioc 0 B))
    (hw : 0 ≤ᵐ[volume.restrict (Ioc 0 B)] w)
    (hresponse : ∀ᵐ t ∂volume.restrict (Ioc 0 B), ∀ φ : ℕ → ℕ, StrictMono φ →
      Tendsto (fun k => Real.exp (-(N (φ k) * J (φ k) t))) atTop (𝓝 0) →
      ∀ ε > 0, ∀ᶠ k in atTop, deriv (J (φ k)) t < w t + ε) :
    ∃ err : ℕ → ℝ, Tendsto err atTop (𝓝 0) ∧
      ∀ n b, b ∈ Icc 0 B →
        max (J n b) 0 ≤ (∫ t in Ioc 0 b, w t) + err n := by
  let P (n : ℕ) (t : ℝ) := max (J n t - cut n) 0
  have hP (n : ℕ) : LipschitzWith K (P n) := by
    have hs : LipschitzWith K (fun t => J n t - cut n) := by
      apply LipschitzWith.of_dist_le_mul
      intro x y
      rw [dist_sub_right]
      exact (hlip n).dist_le_mul x y
    exact hs.max_const _
  have hPd (n : ℕ) (t : ℝ) : deriv (P n) t =
      if cut n < J n t then deriv (J n) t else 0 :=
    deriv_clip (hlip n).continuous _ _
  have hbound (n : ℕ) (t : ℝ) : ‖deriv (P n) t‖ ≤ K :=
    norm_deriv_le_of_lipschitz (hP n)
  have hpoint : ∀ᵐ t ∂volume.restrict (Ioc 0 B),
      Tendsto (fun n => max (deriv (P n) t - w t) 0) atTop (𝓝 0) := by
    filter_upwards [hw, hresponse] with t hwt hresp
    change 0 ≤ w t at hwt
    simp only [hPd]
    apply clippedExcess_tendsto (gap := fun n => Real.exp (-(N n * J n t)))
      (fun n => cut n < J n t) hwt hscale
    · exact fun n => (Real.exp_pos (-(N n * J n t))).le
    · intro n hn
      exact Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_left hn.le (hN n).le))
    · exact hresp
  obtain ⟨hIntegral, hInitial⟩ := clippedExcess_integral (C := K) w (fun n => deriv (P n)) hw
    (fun n => (measurable_deriv _).aestronglyMeasurable) hwi.aestronglyMeasurable
    (fun n => Eventually.of_forall fun t =>
      (le_abs_self _).trans (by simpa only [Real.norm_eq_abs] using hbound n t))
    K.coe_nonneg hpoint
  refine ⟨fun n => cut n + max (J n 0) 0 + ∫ t in Ioc 0 B, max (deriv (P n) t - w t) 0,
    by simpa only [add_zero] using (hcut.add hzero).add hIntegral, ?_⟩
  intro n b hb
  have hi : IntegrableOn (deriv (P n)) (Ioc 0 b) :=
    (integrable_const (K : ℝ)).mono' (measurable_deriv _).aestronglyMeasurable
      (Eventually.of_forall (hbound n))
  have hcmp := hInitial hwi n b hb.2 hi
  have hFTC := integral_deriv_lipschitz (hP n) 0 b
  rw [intervalIntegral.integral_of_le hb.1] at hFTC
  rw [hFTC] at hcmp
  have hinit : P n 0 ≤ max (J n 0) 0 :=
    max_le_max (sub_le_self _ (hc n)) le_rfl
  have hclip : max (J n b) 0 ≤ P n b + cut n := by
    refine max_le ?_ (add_nonneg (le_max_right _ _) (hc n))
    have ht := le_max_left (J n b - cut n) 0
    change J n b ≤ max (J n b - cut n) 0 + cut n
    linarith
  change max (J n b) 0 ≤ (∫ t in Ioc 0 b, w t) +
    (cut n + max (J n 0) 0 + ∫ t in Ioc 0 B, max (deriv (P n) t - w t) 0)
  linarith only [hclip, hcmp, hinit]

end
end HC_RRG.Response

#print axioms HC_RRG.Response.logGap_response_envelope
