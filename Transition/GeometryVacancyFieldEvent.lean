import Transition.GeometryVacancyFieldRootProfile
import Transition.Threshold
namespace Transition.Field
noncomputable section
open Real P8Hardcore Finset Classical Filter Vacancy
variable {C l β : ℝ} {n d : ℕ} {G : Graph n} {H : Finset (Fin n)} {p : Fin n → ℝ}


theorem field_event_whp : ∀ᶠ d in atTop, WithHighProbabilityDegree d (FieldEvent d) := by
  filter_upwards [robust_whp] with d hd
  intro ε hε
  obtain ⟨m,hm⟩ := hd ε hε
  refine ⟨m,fun n hn hn' hdn => (hm n hn hn' hdn).trans ?_⟩
  unfold uniformProb
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  apply Nat.cast_le.mpr
  refine card_le_card (fun G hG => ?_)
  simp only [mem_filter,mem_univ,true_and] at hG ⊢
  exact ⟨hG,G.property⟩

theorem field_nonempty {d} (h : WithHighProbabilityDegree d (FieldEvent d)) :
    ∀ ε : ℝ, 0 < ε → ∃ n₀ : ℕ, ∀ m ≥ n₀, Even (m*d) → d < m →
      let Ω := {H : SimpleGraph (Fin m) // ∀ v, (H.neighborSet v).ncard = d}
      0 < Fintype.card Ω ∧
        1-ε ≤ ((univ.filter (fun H : Ω => FieldEvent d m H.val)).card:ℝ)/Fintype.card Ω := by
  intro ε hε
  obtain ⟨m₀,h₀⟩ := h (min ε (1/2)) (by positivity)
  refine ⟨m₀,fun m hm hem hd' => ?_⟩
  have hp := h₀ m hm hem hd'
  unfold uniformProb at hp
  constructor
  · change 0 < Fintype.card (RegularGraph d m)
    by_contra! hz
    rw [Nat.eq_zero_of_le_zero hz,Nat.cast_zero,div_zero] at hp
    linarith [min_le_right ε (1/2)]
  · exact (sub_le_sub_left (min_le_left ε (1/2)) 1).trans hp

theorem field_interval {b₁ s : ℝ} (ht : Turn d s b₁)
    (hl : l ≤ exp (b₁-power d (-(jointKappa 1000/10)))) : l ≤ 1.05 := by
  have h₀ : 0 ≤ power d (-(jointKappa 1000/10)) := by unfold power; positivity
  exact hl.trans ((exp_le_exp.mpr (show b₁-power d (-(jointKappa 1000/10)) ≤ log 1.05 by
    linarith [ht.2.1])).trans_eq (exp_log (by norm_num)))

end
end Transition.Field
#print axioms Transition.Field.field_event_whp
#print axioms Transition.Field.field_nonempty
