import Transition.RelaxedCorollary
namespace Transition.Relaxed
open Real Filter P8Hardcore
noncomputable section
open Classical

/-- Original first-moment upper bound used at the short scale. -/
def IndependenceUpper : Prop := ∀ᶠ d : ℕ in atTop, WithHighProbabilityDegree d fun n G =>
  ∀ s, Scale d s → ∀ X : State G, (X.val.card:ℝ) ≤ (s + zeta d/(2*L d))*N n d

/-- §3 at activity one suffices for the whole window. -/
def PartitionLower : Prop := ∃ c : ℝ, 0 < c ∧ ∀ᶠ d : ℕ in atTop,
  WithHighProbabilityDegree d fun n G =>
    exp (c*N n d*(L d)^2) ≤ partition G (fun _ => 1)

variable {d n : ℕ}

theorem size_round {k : ℕ} {s p u R : ℝ} (hR : 0 < R) (hp : u ≤ p)
    (hu : 2 ≤ u*R) (hk : (k:ℝ) ≤ (s+u/2)*R) :
    ((k-⌊(s-p)*R⌋₊:ℕ):ℝ) ≤ 2*R*p := by
  by_cases h : ⌊(s-p)*R⌋₊ ≤ k
  · rw [Nat.cast_sub h]
    linarith [Nat.lt_floor_add_one ((s-p)*R),mul_le_mul_of_nonneg_right hp hR.le]
  · rw [Nat.sub_eq_zero_of_le (le_of_not_ge h),Nat.cast_zero]
    linarith [mul_le_mul_of_nonneg_right hp hR.le]

theorem size_event (hd : 0 < d) (hl : 1 ≤ L d) :
    ∀ᶠ n : ℕ in atTop, 2 ≤ (zeta d / L d)*N n d := by
  have hp : 0 < L d := by linarith
  have h1 : 0 < zeta d/L d := by unfold zeta; positivity
  filter_upwards [tendsto_natCast_atTop_atTop.eventually
    (eventually_ge_atTop ((2/(zeta d/L d))*d))] with n hn
  rw [N,mul_comm,← div_le_iff₀ h1,le_div_iff₀ (by positivity : 0 < (d:ℝ))]
  exact hn

theorem graph_estimates (hi : IndependenceUpper) (hz : PartitionLower) :
    GraphEstimates := by
  obtain ⟨c,hc,hz⟩ := hz
  have hl : Tendsto L atTop atTop := Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [large_degree,hi,hz,hl.eventually (eventually_ge_atTop (10/c))]
    with d hd hI hZ hL
  have hl' : 1 ≤ L d := by linarith [hd.2]
  have hp : 0 < L d := by linarith
  have hd' : (1:ℝ) ≤ d := by exact_mod_cast hd.1
  have hup : zeta d / L d ≤ power d (-0.33) := by
    have h1 : 0 ≤ zeta d := by unfold zeta; positivity
    refine le_trans (div_le_self h1 hl') ?_
    exact le_trans (Real.rpow_le_rpow_of_nonpos (by linarith : (0:ℝ)<d)
      (le_mul_of_one_le_right (Nat.cast_nonneg _) hl') (by norm_num : (-0.5:ℝ) ≤ 0))
      (Real.rpow_le_rpow_of_exponent_le hd' (by norm_num : (-0.5:ℝ) ≤ -0.33))
  obtain ⟨m,hm⟩ := eventually_atTop.1 (size_event hd.1 hl')
  have hpair := whp_pair hI hZ (C:=fun n G =>
    (∀ s, Scale d s → ∀ X : State G, (X.val.card:ℝ) ≤ (s + zeta d/(2*L d))*N n d) ∧
    exp (c*N n d*(L d)^2) ≤ partition G (fun _ => 1))
    (fun _ _ _ a b => ⟨a,b⟩)
  intro ε hε
  obtain ⟨l,hl₀⟩ := hpair ε hε
  refine ⟨max m l,fun n hn hp' hdn => le_trans (hl₀ n ((le_max_right _ _).trans hn) hp' hdn)
    (prob_mono ?_)⟩
  intro G h s hs
  have hr : 0 < N n d := div_pos (Nat.cast_pos.mpr (hd.1.trans hdn)) (Nat.cast_pos.mpr hd.1)
  have hh (X : State G) : (X.val.card:ℝ) ≤ (s+zeta d/L d/2)*N n d := by
    rw [div_div,mul_comm (L d) 2]
    exact h.1 s hs X
  have hbig := hm n ((le_max_left _ _).trans hn)
  refine ⟨⟨le_trans (exp_le_exp.mpr ?_) h.2,?_⟩,fun X =>
    size_round hr hup hbig (hh X)⟩
  · linarith [mul_le_mul_of_nonneg_right ((div_le_iff₀ hc).mp hL) (mul_pos hr hp).le]
  · intro X
    simp only [anchorSize,Bool.false_eq_true,if_false]
    rw [mul_div_assoc]
    exact size_round hr le_rfl hbig (hh X)

theorem corollary53_bridge (hshort : ShortLayers) (hcoarse : Profile41)
    (hi : IndependenceUpper) (hz : PartitionLower) : Corollary53 :=
  corollary53_of_profiles hshort hcoarse (graph_estimates hi hz)
end
end Transition.Relaxed
