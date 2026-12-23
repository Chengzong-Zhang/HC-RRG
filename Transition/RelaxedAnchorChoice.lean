import Transition.RelaxedAnchorPair
import Transition.RelaxedAnchorBasins
namespace Transition.Relaxed
open Finset P8Hardcore Real Filter
noncomputable section
open Classical
variable {n d : ℕ} {s : ℝ}

theorem coarse_floor_lower (hd : 0 < d) (hl : 100000000 ≤ L d) (hn : d < n) (hs : Scale d s) :
    1.98*L d*N n d ≤ (coarseSize n d s:ℝ) := by
  have hD : (1:ℝ) ≤ d := by exact_mod_cast hd
  have hp : power d (-0.33) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hD (by norm_num)
  obtain ⟨u,hu,hu',_⟩ := scale_exists_bounds hd hl
  rw [scale_unique hd hu hs] at hu'
  have hN : 1 ≤ N n d := (one_le_div (by positivity : (0:ℝ)<d)).mpr (Nat.cast_le.mpr hn.le)
  have hq : 1.98*L d+1 ≤ s-power d (-0.33) := by linarith
  unfold coarseSize
  linarith only [Nat.lt_floor_add_one ((s-power d (-0.33))*N n d),hN,
    mul_le_mul_of_nonneg_right hq (zero_le_one.trans hN)]

theorem wide_choice_proved :
    ∀ᶠ d : ℕ in atTop, WithHighProbabilityDegree d fun n G =>
      ∀ s, Scale d s → ∀ μ : State G → ℝ, IsProbability μ →
        ∃ S : State G, S.val.card = coarseSize n d s ∧
          Transition.mass μ (wideBasin G S (0.01*N n d)) ≤ 1/2 := by
  filter_upwards [large_degree,separated_proved] with d hd hp
  intro ε hε
  obtain ⟨m,hm⟩ := hp ε hε
  refine ⟨m,fun n hn he hdn => (hm n hn he hdn).trans (prob_mono ?_)⟩
  intro G hG s hs μ hμ
  obtain ⟨S,U,hS,hU,hX⟩ := hG s hs
  have hR : 0.01*N n d ≤ (S.val.card:ℝ)/5 := by
    rw [hS]
    linarith only [coarse_floor_lower hd.1 hd.2 hdn hs,
      mul_le_mul_of_nonneg_right hd.2 (by unfold N; positivity : 0 ≤ N n d),
      show 0 ≤ N n d by unfold N; positivity]
  rcases wide_smaller G S U (by rwa [hS]) hR hμ with h|h
  · exact ⟨S,hS,h⟩
  · exact ⟨U,hU,h⟩

end
end Transition.Relaxed
#print axioms Transition.Relaxed.wide_choice_proved
#print axioms Transition.Relaxed.wide_boundary
