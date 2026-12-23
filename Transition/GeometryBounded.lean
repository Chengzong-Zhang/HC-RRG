import Transition.GeometrySupportCount

namespace Transition
open P8Hardcore Real Filter Finset
noncomputable section
open Classical

/-- R2 1357–1366, including all fixed maximum-degree caps. -/
theorem bounded_degree_sets_of_joint
    (hw : ∀ {κ : ℝ}, 0 < κ → κ ≤ 0.01 →
      ∀ᶠ d in atTop, WithHighProbabilityDegree d (JointProperty d κ)) (K : ℝ) :
    ∀ᶠ d in atTop, WithHighProbabilityDegree d (fun n G =>
      ∀ S : Finset (Fin n), (∀ i ∈ S, ∑ j ∈ S, adjacencyEntry G i j ≤ K) →
      S.card ≤ 2.01*(n:ℝ)*L d/d) := by
  let κ := 0.001/(|K|+1)
  have hκ : 0 < κ := by unfold κ; positivity
  have hk : κ ≤ 0.01 := (div_le_iff₀ (by positivity : 0 < |K|+1)).mpr
    (by linarith [abs_nonneg K])
  have hK : κ*K ≤ 0.001 := by
    unfold κ
    rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity : 0 < |K|+1)]
    linarith [le_abs_self K]
  filter_upwards [hw hκ hk,large_degree] with d h hd
  intro ε hε
  obtain ⟨m,hm⟩ := h ε hε
  refine ⟨m,fun n hn he hdn => ?_⟩
  have hd' : (0:ℝ) < d := Nat.cast_pos.mpr hd.1
  have hN : 1 ≤ N n d := (one_le_div hd').mpr (Nat.cast_le.mpr hdn.le)
  refine (hm n hn he hdn).trans ?_
  unfold uniformProb
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  apply Nat.cast_le.mpr
  apply card_le_card
  intro G hG
  simp only [mem_filter,mem_univ,true_and] at hG ⊢
  intro S hs
  have hf := joint_upper_count hG hd.1 hd.2 hN hκ hK S hs
  exact ((div_le_iff₀ (by linarith : 0 < N n d)).mp hf).trans_eq (by unfold N; ring)

end
end Transition
#print axioms Transition.bounded_degree_sets_of_joint

