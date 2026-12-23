import Transition.RateHigh
import Transition.RateR
import Mathlib.MeasureTheory.Integral.Bochner.Basic

namespace Transition
noncomputable section
open P8Hardcore Real Finset Filter Classical MeasureTheory
open scoped Topology
variable {d : ℕ} {B l : ℝ}

/-- Joint empirical law of the high component and its neighbor sum.
For fixed degree these coordinates take values in a compact box. -/
def RateHighLaw {n : ℕ → ℕ} (G : ∀ k, Graph (n k)) (w : ∀ k, Fin (n k) → ℝ)
    (μ : Measure (ℝ × ℝ)) : Prop :=
  ∀ F : ℝ × ℝ → ℝ, Continuous F →
    Tendsto (fun k => rateAvg (fun i => F (w k i,rateAdj (G k) (w k) i)))
      atTop (𝓝 (∫ x, F x ∂μ))

/-- R2 (rate:h) in a limit. The approximating fields need not solve the
tree equations. The clipping error vanishes under the limiting law. -/
theorem rate_high_limit {n : ℕ → ℕ} (G : ∀ k, Graph (n k)) (w : ∀ k, Fin (n k) → ℝ)
    (μ : Measure (ℝ × ℝ)) [IsProbabilityMeasure μ]
    (r : RateHighReady d B) (hl : 1 ≤ l) (hlB : l ≤ B)
    (hg : ∀ᶠ k in atTop, RateThinWeighted d (n k) (G k))
    (hw : ∀ k i, 0 ≤ w k i ∧ w k i ≤ 1)
    (hμ : RateHighLaw G w μ)
    (hx : ∀ᵐ x ∂μ, 0 ≤ x.2 ∧ (x.1 = 0 ∨
      (1/(2*L d^10) ≤ x.1 ∧ exp x.2*x.1 ≤ l*(1-x.1)))) :
    d*(∫ x, x.1 ∂μ) ≤ (l/(1+l))*(2*L d+8*Real.log (L d)/L d) := by
  let F := fun x : ℝ × ℝ => ratePenalty d l x.1 x.2
  have hc : Continuous F := by
    unfold F ratePenalty rateTrial
    fun_prop
  have he : ∫ x, F x ∂μ = 0 := by
    apply integral_eq_zero_of_ae
    filter_upwards [hx] with x h
    exact rate_penalty_zero r hl hlB h.1 h.2
  have hp := hμ F hc
  rw [he] at hp
  have ha := (hμ Prod.fst continuous_fst).const_mul (d:ℝ)
  have hb := (((hp.const_mul (d:ℝ)).const_add
      (2*L d+8*Real.log (L d)/L d))).const_mul (l/(1+l))
  rw [mul_zero,add_zero] at hb
  refine le_of_tendsto_of_tendsto ha hb ?_
  filter_upwards [hg] with k hk
  exact rate_high_robust hk r.hL hl _ (fun i => (hw k i).1)

def RateGraph (d : ℕ) (B : ℝ) (n : ℕ) (G : SimpleGraph (Fin n)) :=
  RateTestsSemantic d n G ∧ RateThinWeighted d n G ∧ RateHigh d B n G

theorem rate_graph_whp (B : ℝ) :
    ∀ᶠ d in atTop, WithHighProbabilityDegree d (RateGraph d B) := by
  filter_upwards [rate_high_ready B,rate_tests_whp,rate_thin_weighted_whp] with d r h ht
  exact whp_pair h ht (fun _ _ _ hh he =>
    ⟨rate_tests_semantic hh,he,rate_high_of_weighted r he⟩)

theorem rate_graph_and_limit_proved (B : ℝ) :
    ∀ᶠ d in atTop, WithHighProbabilityDegree d (RateGraph d B) ∧
    ∀ l : ℝ, 1 ≤ l → l ≤ B → ∀ (n : ℕ → ℕ) (G : ∀ k, SimpleGraph (Fin (n k)))
      (w : ∀ k, Fin (n k) → ℝ) (μ : Measure (ℝ × ℝ)), IsProbabilityMeasure μ →
      (∀ᶠ k in atTop, RateGraph d B (n k) (G k)) →
      (∀ k i, 0 ≤ w k i ∧ w k i ≤ 1) →
      RateHighLaw G w μ →
      (∀ᵐ x ∂μ, 0 ≤ x.2 ∧ (x.1 = 0 ∨
        (1/(2*L d^10) ≤ x.1 ∧ exp x.2*x.1 ≤ l*(1-x.1)))) →
      d*(∫ x, x.1 ∂μ) ≤ (l/(1+l))*(2*L d+8*Real.log (L d)/L d) := by
  filter_upwards [rate_high_ready B,rate_graph_whp B] with d r h
  refine ⟨h,?_⟩
  intro l hl hB n G w μ hμ hg hw hlim hx
  exact rate_high_limit G w μ r hl hB (hg.mono (fun _ hk => hk.2.1)) hw hlim hx

end
end Transition
#print axioms Transition.rate_high_limit
#print axioms Transition.rate_graph_and_limit_proved
