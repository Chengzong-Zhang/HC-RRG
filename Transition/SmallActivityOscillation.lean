import Transition.SmallActivityPicone
namespace Transition.Relative
open P8Hardcore Finset Real Local
noncomputable section
open Classical
set_option maxHeartbeats 1000000
variable {V : Type} [Fintype V] (G : SimpleGraph V) (u : V → ℝ) (f t : State G → ℝ)


omit [Fintype V] in
theorem oscillation_zero {C : ℝ}
    (hc : ∀ X i (hi : Available G X i), |t (insertState G X i hi) - t X| ≤ C)
    (X : State G) : |t X - t (emptyState G)| ≤ X.val.card * C := by
  by_cases h : X.val = ∅
  · rw [show X = emptyState G by exact Subtype.ext h]
    simp [emptyState]
  obtain ⟨i,hi⟩ := nonempty_iff_ne_empty.mpr h
  let Y := eraseState G X i
  have he : insert i Y.val = X.val := insert_erase hi
  have hy : Available G Y i := ⟨by simp [Y,eraseState], by rw [he];exact X.property⟩
  have hd : Y.val.card + 1 = X.val.card := card_erase_add_one hi
  have hp := hc Y i hy
  rw [show insertState G Y i hy = X from Subtype.ext he] at hp
  have hh := oscillation_zero hc Y
  refine (abs_sub_le _ (t Y) _).trans ((add_le_add hp hh).trans_eq ?_)
  rw [← hd]
  push_cast
  ring
termination_by X.val.card
decreasing_by
  change (X.val.erase i).card < X.val.card
  exact card_erase_lt_of_mem hi

theorem oscillation {C : ℝ} (hC : 0 ≤ C)
    (hc : ∀ X i (hi : Available G X i), |t (insertState G X i hi) - t X| ≤ C)
    (X Y : State G) : |t X - t Y| ≤ 2*(Fintype.card V)*C := by
  have hh (Z : State G) : |t Z - t (emptyState G)| ≤ (Fintype.card V)*C := by
    refine (oscillation_zero G t hc Z).trans (mul_le_mul_of_nonneg_right ?_ hC)
    exact Nat.cast_le.mpr (by simpa using card_le_univ Z.val)
  have h := abs_sub_le (t X) (t (emptyState G)) (t Y)
  rw [abs_sub_comm (t (emptyState G)) (t Y)] at h
  linarith only [h,hh X,hh Y]

theorem bracketing {S : Type} [Fintype S] (μ a : S → ℝ)
    (hs : Nonempty S) (hp : ∀ X, 0 < μ X) (hμ : ∑ X, μ X = 1)
    (hn : normSq μ a = 1) : (∃ X, a X ^ 2 ≤ 1) ∧ (∃ X, 1 ≤ a X ^ 2) := by
  classical
  unfold normSq mean at hn
  dsimp only at hn
  constructor
  · by_contra! h
    have ht : ∑ X, μ X < ∑ X, μ X * a X ^ 2 :=
      sum_lt_sum_of_nonempty univ_nonempty fun X _ => lt_mul_of_one_lt_right (hp X) (h X)
    rw [hμ,hn] at ht
    exact (lt_irrefl (1:ℝ)) ht
  by_contra! h
  have ht : ∑ X, μ X * a X ^ 2 < ∑ X, μ X :=
    sum_lt_sum_of_nonempty univ_nonempty fun X _ => mul_lt_of_lt_one_right (hp X) (h X)
  rw [hμ,hn] at ht
  exact (lt_irrefl (1:ℝ)) ht

theorem amplitude {C α : ℝ} (hC : 0 ≤ C)
    (hc : ∀ X i (hi : Available G X i), |t (insertState G X i hi) - t X| ≤ C)
    (hu : ∀ i, 0 < u i) (hn : normSq (hardCore G u) f = 1)
    (ha : 0 ≤ α) (he : ∀ X, t X = α * log (f X ^ 2))
    (X : State G) : |t X| ≤ 2*(Fintype.card V)*C := by
  obtain ⟨⟨Y,hY⟩,⟨Z,hZ⟩⟩ := bracketing (hardCore G u) f ⟨emptyState G⟩
    (hardCore_pos G u hu) (hardCore_sum G u (fun i => (hu i).le)) hn
  have hy : t Y ≤ 0 := by
    rw [he]
    exact mul_nonpos_of_nonneg_of_nonpos ha (log_nonpos (sq_nonneg _) hY)
  have hz : 0 ≤ t Z := by
    rw [he]
    exact mul_nonneg ha (log_nonneg hZ)
  exact abs_le.mpr ⟨by linarith only [hz,(abs_le.mp (oscillation G t hC hc X Z)).1],
    by linarith only [hy,(abs_le.mp (oscillation G t hC hc X Y)).2]⟩
end
end Transition.Relative

#print axioms Transition.Relative.amplitude