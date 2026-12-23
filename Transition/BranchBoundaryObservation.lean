import Transition.BranchProductTV

namespace Transition.BranchPosterior
open Classical Finset P8Hardcore Filter
open scoped Topology
noncomputable section

variable {Ω : Type} [Fintype Ω]

theorem conditionalObservation_probability (μ p : Ω → ℝ) (hμ : IsProbability μ)
    (hp : ∀ x, 0 ≤ p x ∧ p x ≤ 1) {q : ℝ} (hq : 0 < q) (hq' : q < 1)
    (hm : mean μ p = q) (v : Bool) : IsProbability (conditionalObservation μ p q v) := by
  have hc : 0 < 1-q := sub_pos.mpr hq'
  unfold IsProbability
  cases v
  · simp only [conditionalObservation,Bool.false_eq_true,if_false]
    refine ⟨fun x => div_nonneg (mul_nonneg (hμ.1 x) (sub_nonneg.mpr (hp x).2)) hc.le,?_⟩
    simp only [← sum_div,mul_sub,mul_one,sum_sub_distrib,hμ.2,show (∑ x, μ x*p x) = q from hm,
      div_self hc.ne']
  · simp only [conditionalObservation,if_true]
    refine ⟨fun x => div_nonneg (mul_nonneg (hμ.1 x) (hp x).1) hq.le,?_⟩
    rw [← sum_div,show (∑ x, μ x*p x) = q from hm,div_self hq.ne']

def parentObservation (μ p : Ω → ℝ) (q : ℝ) (v : Bool) : Ω → ℝ :=
  if v then conditionalObservation μ p q false else μ

theorem parentObservation_tv_le (μ p : Ω → ℝ) {q : ℝ} (hq : 0 < q) (hq' : q < 1)
    (v w : Bool) :
    totalVariation (parentObservation μ p q v) (parentObservation μ p q w) ≤
      totalVariation (conditionalObservation μ p q true) (conditionalObservation μ p q false) := by
  have hc : 0 < 1-q := sub_pos.mpr hq'
  let m := conditionalObservation μ p q false
  let n := conditionalObservation μ p q true
  have hpoint (x : Ω) : μ x - m x = q*(n x-m x) := by
    unfold m n conditionalObservation
    simp only [Bool.false_eq_true,if_false,if_true]
    field_simp [hq.ne',hc.ne']
    ring
  have hn : 0 ≤ totalVariation n m := div_nonneg (sum_nonneg fun _ _ => abs_nonneg _) (by norm_num)
  have htv : totalVariation μ m ≤ totalVariation n m := by
    unfold totalVariation
    simp_rw [hpoint,abs_mul,abs_of_pos hq,← mul_sum, mul_div_assoc]
    exact mul_le_of_le_one_left hn hq'.le
  have hsym : totalVariation m μ = totalVariation μ m := by
    unfold totalVariation
    simp only [abs_sub_comm (m _)]
  cases v <;> cases w
  · simpa [parentObservation,totalVariation] using hn
  · exact htv
  · exact hsym.symm ▸ htv
  · simpa [parentObservation,totalVariation] using hn

/-- The observations in a fixed collection of outward branches have
asymptotically the same law under all initial parent-bit assignments. -/
theorem finite_parent_observations_converge :
    ∃ B : ℕ, ∀ b ≥ B, ∀ l q : ℝ, 0 ≤ l → l ≤ 2 → 0 < q → q < 1 →
      l*(1-q)^b*(1-q) = q → ∀ m : ℕ, ∀ a c : ℕ → Fin m → Bool,
      Tendsto (fun k : ℕ =>
        let μ := (generationPosterior b l q (k+1)).1
        let p := (generationPosterior b l q (k+1)).2
        totalVariation
          (fun w : Fin m → Generation b (k+1) => ∏ i, parentObservation μ p q (a k i) (w i))
          (fun w => ∏ i, parentObservation μ p q (c k i) (w i))) atTop (𝓝 0) := by
  obtain ⟨B,hB⟩ := generation_nonreconstruction
  refine ⟨B,fun b hb l q hl hl' hq hq' hfix m a c => ?_⟩
  have ht := (hB b hb l q hl hl' hq hq' hfix).const_mul (m:ℝ)
  rw [mul_zero] at ht
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht
    (fun _ => div_nonneg (sum_nonneg fun _ _ => abs_nonneg _) (by norm_num)) ?_
  intro k
  let μ := (generationPosterior b l q (k+1)).1
  let p := (generationPosterior b l q (k+1)).2
  have hg := generation_invariants b hl hq.le hq' hfix (k+1)
  have hp (v : Bool) : IsProbability (parentObservation μ p q v) := by
    cases v
    · exact hg.1
    · exact conditionalObservation_probability μ p hg.1 hg.2.2.1 hq hq' hg.2.1 false
  exact (product_tv m _ _ (fun i => hp (a k i)) (fun i => hp (c k i))).trans
    ((sum_le_sum fun i _ => parentObservation_tv_le μ p hq hq' (a k i) (c k i)).trans_eq
      (by simp only [sum_const,nsmul_eq_mul,card_univ,Fintype.card_fin,generationTV,μ,p]))

end
end Transition.BranchPosterior

#print axioms Transition.BranchPosterior.finite_parent_observations_converge
