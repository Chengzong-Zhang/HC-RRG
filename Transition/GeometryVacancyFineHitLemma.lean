import Transition.GeometryVacancyFineHitClaim
import Transition.GeometryScale

namespace Transition
noncomputable section
open P8Hardcore Real Finset Classical Filter
open Field.Fine.Hit

/-- Stronger than Lemma 7.2. Product tests do not require a witness T
and remain valid up to scaled total weight 3 log d. -/
def Lemma72 : Prop :=
  ∀ᶠ d in atTop, WithHighProbabilityDegree d (Field.Fine.Hit.Claim d)

theorem lemma72_proved : Lemma72 := large.mono fun _ r => claim_whp r

theorem lemma72_semantic_proved : Lemma72Semantic := by
  apply eventually_atTop.mp
  filter_upwards [large,lemma72_proved,geom_ll.eventually
    (gt_mem_nhds (by norm_num : (0:ℝ)<0.01))] with d r hh hl
  have hlog : 3*log (L d) ≤ 0.1*L d := by
    have hp : 0 < L d := by linarith [r.hl]
    have h := (div_lt_iff₀ hp).mp hl
    linarith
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
    exact ⟨mem_univ _,semantic_bridge r (r.pos.trans hd') hlog hG.2⟩

end
end Transition
#check (Transition.lemma72_proved : Transition.Lemma72)
#check (Transition.lemma72_semantic_proved : Transition.Lemma72Semantic)
#print axioms Transition.lemma72_proved
#print axioms Transition.lemma72_semantic_proved
