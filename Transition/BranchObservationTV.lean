import Transition.BranchGeneration

namespace Transition.BranchPosterior
open Finset P8Hardcore Filter Real
open scoped Topology
noncomputable section

/-- The observation law under a prescribed root bit, obtained from the
unconditional observation law and its posterior. -/
def conditionalObservation {Ω : Type} (μ p : Ω → ℝ) (q : ℝ) (root : Bool) (x : Ω) :=
  μ x * (if root then p x else 1-p x) / (if root then q else 1-q)

/-- The recursive observation law is exactly the conditional law of
independent child branches. A vacant parent gives unconditioned children,
and an occupied parent gives children conditioned to have vacant roots. -/
theorem generation_conditionals_succ (b k : ℕ) {l q : ℝ}
    (hl : 0 ≤ l) (hq : 0 < q) (hq' : q < 1) (hfix : l*(1-q)^b*(1-q) = q)
    (w : Fin b → Generation b k) :
    let μ := (generationPosterior b l q k).1
    let p := (generationPosterior b l q k).2
    let μ' := (generationPosterior b l q (k+1)).1
    let p' := (generationPosterior b l q (k+1)).2
    conditionalObservation μ' p' q false w = productWeight μ w ∧
    conditionalObservation μ' p' q true w =
      productWeight (conditionalObservation μ p q false) w := by
  intro μ p μ' p'
  let U := packet (fun x => 1-p x) (b := b)
  have ha := generation_invariants b hl hq.le hq' hfix k
  have hu : 0 ≤ U w := prod_nonneg fun i _ => sub_nonneg.mpr (ha.2.2.1 (w i)).2
  have hden : 0 < 1+l*U w := by linarith only [mul_nonneg hl hu]
  have hq₀ : 0 < 1-q := sub_pos.mpr hq'
  have hμ' : μ' w = (1-q)*(1+l*U w)*productWeight μ w := rfl
  have hp' : p' w = l*U w/(1+l*U w) := rfl
  constructor
  · simp only [conditionalObservation,Bool.false_eq_true,if_false,hμ',hp']
    field_simp [hden.ne',hq₀.ne'] <;> ring
  · simp only [conditionalObservation,if_true,Bool.false_eq_true,if_false,hμ',hp',productWeight]
    rw [prod_div_distrib,prod_mul_distrib,prod_const,card_univ,Fintype.card_fin]
    change (1-q)*(1+l*U w)*(∏ i, μ (w i))*(l*U w/(1+l*U w))/q =
      ((∏ i, μ (w i))*U w)/(1-q)^b
    field_simp [hden.ne',hq.ne',hq₀.ne']
    linear_combination ((1+l*U w)*(∏ i, μ (w i))*U w)*hfix

theorem observation_tv_bound {Ω : Type} [Fintype Ω] (μ p : Ω → ℝ)
    (hμ : IsProbability μ) {q : ℝ} (hq : 0 < q) (hq' : q < 1) (hm : mean μ p = q) :
    totalVariation (conditionalObservation μ p q true) (conditionalObservation μ p q false) ≤
      sqrt (variance μ p)/(2*q*(1-q)) := by
  have hqc : 0 < 1-q := sub_pos.mpr hq'
  have hden : 0 < q*(1-q) := mul_pos hq hqc
  have hpoint (x : Ω) :
      |conditionalObservation μ p q true x - conditionalObservation μ p q false x| =
        μ x * |p x-q|/(q*(1-q)) := by
    rw [show conditionalObservation μ p q true x - conditionalObservation μ p q false x =
        μ x*(p x-q)/(q*(1-q)) by
      simp only [conditionalObservation,Bool.true_eq_false,if_false,if_true]
      field_simp [hq.ne',hqc.ne'] <;> ring]
    rw [abs_div,abs_mul,abs_of_nonneg (hμ.1 x),abs_of_pos hden]
  have hs := sum_sq_le_sum_mul_sum_of_sq_eq_mul (univ : Finset Ω)
    (r := fun x => μ x * |p x-q|) (f := μ) (g := fun x => μ x*(p x-q)^2)
    (fun x _ => hμ.1 x) (fun x _ => mul_nonneg (hμ.1 x) (sq_nonneg _))
    (fun x _ => by rw [mul_pow,sq_abs]; ring)
  rw [hμ.2,one_mul] at hs
  have hnorm : (∑ x, μ x*|p x-q|) ≤ sqrt (variance μ p) := by
    have hv : 0 ≤ variance μ p := sum_nonneg fun x _ => mul_nonneg (hμ.1 x) (sq_nonneg _)
    apply (le_sqrt (sum_nonneg fun x _ => mul_nonneg (hμ.1 x) (abs_nonneg _)) hv).mpr
    rw [variance,hm]
    exact hs
  unfold totalVariation
  simp_rw [hpoint]
  rw [← sum_div,div_div,show q*(1-q)*2 = 2*q*(1-q) by ring]
  exact div_le_div_of_nonneg_right hnorm (mul_nonneg (by positivity) hqc.le)

def generationTV (b : ℕ) (l q : ℝ) (k : ℕ) : ℝ :=
  let μ := (generationPosterior b l q k).1
  let p := (generationPosterior b l q k).2
  totalVariation (conditionalObservation μ p q true) (conditionalObservation μ p q false)

theorem generation_nonreconstruction :
    ∃ B : ℕ, ∀ b ≥ B, ∀ l q : ℝ, 0 ≤ l → l ≤ 2 → 0 < q → q < 1 →
      l*(1-q)^b*(1-q) = q →
      Tendsto (fun k => generationTV b l q (k+1)) atTop (𝓝 0) := by
  obtain ⟨B,hB⟩ := generation_posterior_decay
  refine ⟨B,fun b hb l q hl hl' hq hq' hfix => ?_⟩
  have hdecay := hB b hb l q hl hl' hq.le hq' hfix
  have hp : Tendsto (fun k : ℕ => (1/2:ℝ)^k) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have hv : Tendsto (fun k => generationVariance b l q (k+1)) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa only [zero_mul] using hp.mul_const (generationVariance b l q 1))
      (fun k => generationVariance_nonneg b hl hq.le hq' hfix (k+1)) hdecay
  have hf := (continuous_sqrt.continuousAt.tendsto.comp hv).div_const (2*q*(1-q))
  rw [sqrt_zero,zero_div] at hf
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hf
  · exact fun k => div_nonneg (sum_nonneg fun _ _ => abs_nonneg _) (by norm_num)
  · intro k
    have h := generation_invariants b hl hq.le hq' hfix (k+1)
    exact observation_tv_bound _ _ h.1 hq hq' h.2.1

end
end Transition.BranchPosterior

#print axioms Transition.BranchPosterior.generation_nonreconstruction
