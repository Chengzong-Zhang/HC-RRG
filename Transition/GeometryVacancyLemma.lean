import Transition.GeometryVacancySemantic

namespace Transition
noncomputable section
open P8Hardcore Real Finset Classical Filter

/-- Lemma 6.4 of R2. The statement supplies absolute, simultaneous
constants 7 and 23 in (cr:r0) and (cr:y), respectively. -/
def Lemma64 : Prop :=
  ∀ C : ℝ, 1 ≤ C → ∀ᶠ d : ℕ in atTop,
    WithHighProbabilityDegree d (Vacancy.Claim d (jointSmall C/10000))

theorem lemma64_proved : Lemma64 := by
  intro C hC
  have hp : 0 < C+1 := by linarith
  apply Vacancy.claim_whp
  · unfold jointSmall
    positivity
  · unfold jointSmall
    rw [div_le_iff₀ (by norm_num : (0:ℝ) < 10000),div_le_iff₀ hp]
    linarith

theorem lemma64_semantic_proved : Lemma64Semantic := by
  intro C hC
  apply eventually_atTop.mp
  filter_upwards [large_degree,lemma64_proved C hC] with d hd hh
  intro ε hε
  obtain ⟨m,hm⟩ := hh (min ε (1/2)) (by positivity)
  refine ⟨m,fun n hn he hd' => ?_⟩
  have hp := hm n hn he hd'
  unfold uniformProb at hp
  constructor
  · change 0 < Fintype.card (RegularGraph d n)
    by_contra! hz
    rw [Nat.eq_zero_of_le_zero hz,Nat.cast_zero,div_zero] at hp
    linarith [min_le_right ε (1/2)]
  · refine ((sub_le_sub_left (min_le_left ε (1/2)) 1).trans hp).trans ?_
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
    apply Nat.cast_le.mpr
    refine card_le_card (fun G hG => ?_)
    simp only [mem_filter] at hG ⊢
    exact ⟨mem_univ _,Vacancy.semantic_bridge hd.1 (hd.1.trans hd') G.property hG.2⟩

end
end Transition
#check (Transition.lemma64_proved : Transition.Lemma64)
#check (Transition.lemma64_semantic_proved : Transition.Lemma64Semantic)
#print axioms Transition.lemma64_proved
#print axioms Transition.lemma64_semantic_proved
