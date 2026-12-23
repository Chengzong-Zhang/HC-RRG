import Transition.SmallActivityPayment
import Transition.SmallActivityVariance
namespace Transition.Local
open P8Hardcore Finset
noncomputable section
open Classical
set_option maxHeartbeats 700000
variable {V : Type} [Fintype V] (G : SimpleGraph V)

theorem forest_trial (ha : G.IsAcyclic) (S : Finset V) (u b : V → ℝ)
    (hu : ∀ k, 0 ≤ u k) (hs : Supported u S) (hx : ∀ k, u k ≤ 2) :
    ∃ a : ℝ, mean (hardCore G u) (fun X => (linear G b X - a)^2) ≤
        ∑ k, credit G u b k := by
  induction S using Finset.strongInductionOn generalizing u b
  rename_i S ih
  all_goals
    by_cases hn : S.Nonempty
    · obtain ⟨i,j,hl⟩ := leaf_exists G ha S hn
      have hv (k) : prune u i j k ≤ 2 := by
        have hi := hu i
        unfold prune
        split_ifs
        · norm_num
        · exact (div_le_iff₀ (by positivity : 0 < 1+u i)).mpr (by linarith [hx k])
        · exact hx _
      obtain ⟨a,h⟩ := ih (S.erase i) (erase_ssubset hl.1) (prune u i j) (shifted u i j b)
        (prune_nonneg u i j hu) (prune_supported u i j hs) hv
      refine ⟨a + theta u i * b i,?_⟩
      rw [leaf_square G u i j hl hu hs]
      exact (add_le_add h le_rfl).trans (leaf_payment G u i j hl hu hs hx b)
    · have hz := not_nonempty_iff_eq_empty.mp hn
      refine ⟨0,?_⟩
      have he : mean (hardCore G u) (fun X => (linear G b X - 0)^2) = 0 := by
        apply sum_eq_zero
        intro X _
        by_cases he : X.val ⊆ S
        · have h0 : X.val = ∅ := by simpa [hz] using he
          simp [linear,h0]
        · simp [hardCore,weight_out G u hs X he]
      rw [he]
      exact sum_nonneg fun k _ => le_trans
        (mul_nonneg (by norm_num : (0:ℝ) ≤ 11)
          (mul_nonneg (prob_nonneg G u k hu) (sq_nonneg _)))
        (credit_bounds G u hu hx b k).1

/-- Uniform linear variance on any forest, including zero activities,
obtained by removing leaves and tracking the marginal odds. -/
theorem forest_variance (ha : G.IsAcyclic) (u : V → ℝ) (hu : ∀ k, 0 ≤ u k)
    (hx : ∀ k, u k ≤ 2) (b : V → ℝ) :
    variance (hardCore G u) (linear G b) ≤ 100 * ∑ k, prob G u k * (b k)^2 := by
  obtain ⟨a,h⟩ := forest_trial G ha univ u b hu (by intro k hk; simp at hk) hx
  refine (Small.variance_compare (hc_prob G u hu) _ a).trans (h.trans ?_)
  rw [mul_sum]
  exact sum_le_sum fun k _ => (credit_bounds G u hu hx b k).2
end
end Transition.Local
#print axioms Transition.Local.forest_variance
