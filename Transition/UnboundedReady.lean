import Transition.UnboundedComparison
namespace Transition.Relaxed
open Real Filter P8Hardcore
noncomputable section
open Classical

/-- Simultaneous preparation for the exterior and interior strip estimates. -/
def wideReady (d : ℕ) {n : ℕ} (G : Graph n) : Prop :=
  0 < d ∧ 100000000 ≤ L d ∧ 0 < N n d ∧
  Real.log 16 ≤ 0.00001*(N n d*L d) ∧
  Real.log ((n:ℝ)+1) ≤ 0.00001*(N n d*L d) ∧
  ∃ s D : ℝ, Scale d s ∧ coarseLayers G d s D ∧
    D*power d (-0.302) ≤ 1 ∧
    ∀ z : ℝ, 1.05 ≤ z → ∃ S : State G,
      S.val.card = coarseSize n d s ∧
      1.98*L d*N n d ≤ (S.val.card:ℝ) ∧
      Transition.mass (law G z) (wideBasin G S (0.01*N n d)) ≤ 1/2

theorem wide_ready_proved :
    ∀ᶠ d : ℕ in atTop, WithHighProbabilityDegree d fun _ G => wideReady d G := by
  obtain ⟨D,hD,hp⟩ := profile41_proved
  filter_upwards [hp,wide_choice_proved,large_degree,
    (neg_power_limit (a:=0.302) (by norm_num)).eventually (gt_mem_nhds (one_div_pos.mpr hD))]
    with d hprof hchoice hd herr
  have he : D * power d (-0.302) ≤ 1 := by
    rw [mul_comm]
    exact (le_div_iff₀ hD).mp herr.le
  obtain ⟨k,hk⟩ := eventually_atTop.mp (wide_size_ready hd.1 hd.2)
  have hh := whp_pair hprof hchoice (C:=fun n G =>
    (∀ s, Scale d s → coarseLayers G d s D) ∧
    (∀ s, Scale d s → ∀ μ : State G → ℝ, IsProbability μ →
      ∃ S : State G, S.val.card = coarseSize n d s ∧
        Transition.mass μ (wideBasin G S (0.01*N n d)) ≤ 1/2)) (fun _ _ _ a b => ⟨a,b⟩)
  intro ε hε
  obtain ⟨m,hm⟩ := hh ε hε
  refine ⟨max m k,fun n hn hp' hdn => ?_⟩
  obtain ⟨hl,hpoly⟩ := hk n ((le_max_right _ _).trans hn)
  have hN : 0 < N n d := div_pos (Nat.cast_pos.mpr (hd.1.trans hdn)) (Nat.cast_pos.mpr hd.1)
  haveI : NeZero n := ⟨(hd.1.trans hdn).ne'⟩
  obtain ⟨s,hs,_⟩ := scale_exists_bounds hd.1 hd.2
  refine (hm n ((le_max_left _ _).trans hn) hp' hdn).trans (prob_mono ?_)
  intro G hG
  refine ⟨hd.1,hd.2,hN,hl,hpoly,s,D,hs,hG.1 s hs,he,?_⟩
  intro z hz
  have hz' : 0 < z := by linarith
  obtain ⟨S,hS,hsmall⟩ := hG.2 s hs (law G z) (probability_law G hz')
  have hsize := coarse_floor_lower hd.1 hd.2 hdn hs
  exact ⟨S,hS,by rwa [hS],hsmall⟩

end
end Transition.Relaxed
#print axioms Transition.Relaxed.wide_ready_proved
