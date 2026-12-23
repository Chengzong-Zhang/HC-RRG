import Transition.GeometryVacancyFineNearEmpirical
import Transition.GeometryVacancyFineNearSpec

namespace Transition
noncomputable section
open Real P8Hardcore Finset Classical Filter MeasureTheory
open Field.Fine.Refined

def Theorem71 : Prop :=
  ∀ᶠ d : ℕ in atTop, 0 < d ∧
    ((∃! s, Scale d s) ∧ ∀ s, Scale d s → ∃! b₁, Turn d s b₁) ∧
    WithHighProbabilityDegree d (Event d) ∧ Claim d (Event d)

theorem theorem71_proved : Theorem71 := by
  filter_upwards [degree_large,thresholds_proved,event_whp,Field.Fine.regime_eventually]
    with d q ht he hr
  exact ⟨q.pos,ht,he,empirical q hr⟩

theorem theorem71_semantic_of_native (h : Theorem71) : Theorem71Semantic := by
  refine ⟨13,by norm_num,eventually_atTop.mp ?_⟩
  filter_upwards [h] with d hd
  obtain ⟨hp,⟨hs,hb⟩,he,hc⟩ := hd
  refine ⟨hp,hs,hb,Event d,?_,?_⟩
  · intro ε hε
    obtain ⟨m₀,h₀⟩ := he (min ε (1/2)) (by positivity)
    refine ⟨m₀,fun m hm hem hd' => ?_⟩
    have h₁ := h₀ m hm hem hd'
    unfold uniformProb at h₁
    constructor
    · change 0 < Fintype.card (RegularGraph d m)
      by_contra! hz
      rw [Nat.eq_zero_of_le_zero hz,Nat.cast_zero,div_zero] at h₁
      linarith [min_le_right ε (1/2)]
    · exact (sub_le_sub_left (min_le_left ε (1/2)) 1).trans h₁
  · intro V _ T o ht hreg n G hg σ c ν hν hlim b s b₁ hlow hu hG hs' hb'
    obtain ⟨hprof,hr⟩ := hc V T o ht hreg n G hg σ c ν hν hlim (exp b) hlow hG hu s hs'
    rw [log_exp] at hprof hr
    refine ⟨fun hne => ?_,hr b₁ hb'⟩
    obtain ⟨x,hx,hx',h₁,h₂⟩ := (hprof hne).2
    exact ⟨x,hx,hx'.trans (by norm_num),h₁,h₂.trans
      (mul_le_mul_of_nonneg_right (by norm_num : (2:ℝ) ≤ 13) (rpow_nonneg (Nat.cast_nonneg _) _))⟩

theorem theorem71_semantic_proved : Theorem71Semantic :=
  theorem71_semantic_of_native theorem71_proved

end
end Transition
#check (Transition.theorem71_proved : Transition.Theorem71)
#check (Transition.theorem71_semantic_proved : Transition.Theorem71Semantic)
#print axioms Transition.theorem71_proved
#print axioms Transition.theorem71_semantic_proved
