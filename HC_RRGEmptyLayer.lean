import Transition.BranchHeapSpinSemantic

namespace HC_RRG
open Classical MeasureTheory Real Transition Transition.BranchHeap Transition.Band
open scoped ENNReal
noncomputable section
set_option maxHeartbeats 700000

private theorem branch_parameter_unique {κ : ℕ} {l q r : ℝ} (hl : 0 < l)
    (hq : q < 1) (hr : r < 1)
    (heq : q/(1-q) = l*(1-q)^κ) (her : r/(1-r) = l*(1-r)^κ) : q = r := by
  have eq (x : ℝ) (hx : x < 1) (he : x/(1-x) = l*(1-x)^κ) : x = l*(1-x)^(κ+1) := by
    rw [pow_succ,← mul_assoc]
    exact (div_eq_iff (sub_pos.mpr hx).ne').mp he
  have hle (x y : ℝ) (hx : x < 1) (hy : y < 1) (he : x/(1-x) = l*(1-x)^κ)
      (hf : y/(1-y) = l*(1-y)^κ) : x ≤ y := by
    by_contra! hxy
    have hpow := pow_le_pow_left₀ (show 0 ≤ 1-x by linarith)
      (show 1-x ≤ 1-y by linarith) (κ+1)
    have hmul := mul_le_mul_of_nonneg_left hpow hl.le
    rw [← eq x hx he,← eq y hy hf] at hmul
    exact (not_lt_of_ge hmul) hxy
  exact le_antisymm (hle q r hq hr heq her) (hle r q hr hq her heq)

private theorem product_bound_mono {κ : ℕ} {activity q c c' : ℝ} (hcc : c ≤ c')
    (h : ProductConclusion κ activity q c) : ProductConclusion κ activity q c' := by
  refine ⟨h.1,?_⟩
  intro ρ hρ hbranch ν F hF hF₂ hcenter
  exact (h.2 ρ hρ hbranch F hF hF₂ hcenter).trans
    (mul_le_mul_right' (ENNReal.ofReal_le_ofReal hcc) _)

/-- F.2 on the product of the κ homogeneous branches. The small-activity
coefficient is the manuscript's `1/c = 1000`. The quantification over ε is
the uniform first-order estimate in the large-activity range. -/
def EmptyLayerTrace : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ B : ℕ, ∀ κ ≥ B, ∀ activity : ℝ, 0 < activity → activity ≤ 1.05 →
    ∀ {V : Type} (G : SimpleGraph V) (μ : Measure (V → Bool)) [IsProbabilityMeasure μ],
      G.IsTree → (∀ v, (G.neighborSet v).ncard = κ+1) →
      TreeGibbs G μ activity → TreeMarkovLaw G (κ+1) μ activity →
      ∀ q : ℝ, 0 < q → q < 1 → q/(1-q) = activity*(1-q)^κ →
        (activity < 1/(Real.log (κ+1))^2 → ProductConclusion κ activity q 1000) ∧
        (1/(Real.log (κ+1))^2 ≤ activity → ProductConclusion κ activity q ((1+ε)/Real.log (κ+1)))

theorem emptyLayerTrace : EmptyLayerTrace := by
  intro ε hε
  obtain ⟨B,hB⟩ := lemma131_spin_semantic_proved ε hε
  refine ⟨B,?_⟩
  intro κ hκ activity ha hu V G μ inst ht hreg hg hm q _ hq hfix
  obtain ⟨r,_,hr,hrfix,hsmall,hlarge⟩ := hB κ hκ activity ha hu G μ ht hreg hg hm
  have he : q = r := branch_parameter_unique ha hq hr hfix hrfix
  rw [he]
  exact ⟨fun h => product_bound_mono (by norm_num : (4:ℝ) ≤ 1000) (hsmall h),hlarge⟩

end
end HC_RRG

#print axioms HC_RRG.emptyLayerTrace
