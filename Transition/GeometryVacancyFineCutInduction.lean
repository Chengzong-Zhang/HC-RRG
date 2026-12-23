import Transition.GeometryVacancyFineCutLayer
namespace Transition.Field.Fine.Cut
noncomputable section
open Real P8Hardcore Finset Classical Filter
variable {n d : ℕ} {G : Graph n} {S T : Finset (Fin n)}
variable {A B C M m τ η : ℝ} {x y w : Fin n → ℝ}


theorem layer_rule (ht : 0 < τ) (he : 0 < η) (hb : 0 ≤ B)
    (hw : ∀ S : Finset (Fin n), |∑ i ∈ S, w i| ≤ A*S.card+B*√(S.card:ℝ)+C)
    (hM : 0 ≤ M) (hx : ∀ i, 0 ≤ x i ∧ x i ≤ M)
    (S : Finset ℝ) (hs : ∀ z ∈ S, 0 < z ∧ z < M)
    (hs' : ∀ i, 0 < x i → x i < M → x i ∈ S) :
    Rule w x A B C M τ η := by
  induction S using Finset.strongInductionOn generalizing M x
  rename_i S ih
  rcases S.eq_empty_or_nonempty with h|h
  · have h₀ (i) : x i ≤ 0 ∨ x i = M := by
      by_cases hi : 0 < x i
      · exact Or.inr ((hx i).2.eq_of_not_lt (fun hi' => by simpa [h] using hs' i hi hi'))
      exact Or.inl (le_of_not_gt hi)
    refine layer_step le_rfl hM ht he hb h₀ hw ?_
    simp [Rule,potential,fun i => min_eq_right (hx i).1]
  obtain ⟨m,hm,hmax⟩ := exists_max_image S id h
  obtain ⟨hm₀,hm₁⟩ := hs _ hm
  have h₀ (i) : x i ≤ m ∨ x i = M := by
    rcases (hx i).2.eq_or_lt with hi|hi
    · exact Or.inr hi
    left
    rcases (hx i).1.eq_or_lt with hi'|hi'
    · rw [← hi']; exact hm₀.le
    exact hmax _ (hs' i hi' hi)
  refine layer_step hm₀.le hm₁.le ht he hb h₀ hw
    (ih (S.erase m) (erase_ssubset hm) hm₀.le
      (fun i => ⟨le_min (hx i).1 hm₀.le,min_le_right _ _⟩) ?_ ?_)
  · intro z hz
    obtain ⟨hne,hz⟩ := mem_erase.mp hz
    exact ⟨(hs z hz).1,lt_of_le_of_ne (hmax z hz) hne⟩
  · intro i h₁ h₂
    have h₃ : x i < m := lt_of_not_ge fun hi => not_le.mpr h₂ (le_min hi le_rfl)
    rw [min_eq_left h₃.le] at h₁ ⊢
    exact mem_erase.mpr ⟨h₃.ne,hs' i h₁ (h₃.trans hm₁)⟩

theorem linear (ht : 0 < τ) (he : 0 < η) (hb : 0 ≤ B)
    (hw : ∀ S : Finset (Fin n), |∑ i ∈ S, w i| ≤ A*S.card+B*√(S.card:ℝ)+C)
    (hM : 0 ≤ M) (hx : ∀ i, 0 ≤ x i ∧ x i ≤ M) :
    Rule w x A B C M τ η := by
  refine layer_rule ht he hb hw hM hx ((univ.image x).filter (fun z => 0 < z ∧ z < M))
    (fun _ h => (mem_filter.mp h).2) ?_
  exact fun i h₁ h₂ => mem_filter.mpr ⟨mem_image_of_mem _ (mem_univ i),h₁,h₂⟩

end
end Transition.Field.Fine.Cut
#print axioms Transition.Field.Fine.Cut.linear

