import Transition.BarrierRate
import Transition.Threshold
namespace Transition
noncomputable section
open Real Filter Classical P8Hardcore
open scoped Topology
attribute [local instance high] Small.stateFintype
variable {d n : ℕ} {s B δ b a : ℝ} {P : ∀ m, Graph m → Prop}

theorem gap_one_of_log (G : Graph n) [Nonempty (Fin n)]
    (ha : logInverseBirthGap G 0 ≤ Real.log n) :
    1/(2*(n:ℝ)^2) ≤ gap G 1 := by
  have hn : 0 < (n:ℝ) := by exact_mod_cast (Fin.pos_iff_nonempty.mpr inferInstance : 0 < n)
  have hg : 0 < gap G 1 := by
    rw [Small.gap_bridge]
    exact gap_positive_general G one_pos
  rw [inverse_log_identity,clockScale,Fintype.card_fin,Real.exp_zero,
    ← Real.log_mul (by positivity) hg.ne',neg_le,← Real.log_inv,
    Real.log_le_log_iff (by positivity) (by positivity)] at ha
  apply le_of_mul_le_mul_left _ (show 0 < (n:ℝ)*(1+1) by positivity)
  refine le_trans (le_of_eq ?_) ha
  field_simp <;> ring

theorem gap_one_of_modes (hc : Critical d s B a) (hδ : 0 < δ) (hs : δ < B)
    (hb : 0 < b) (hu : b+δ ≤ 0.05) (he : ProfileSubsequence d s b δ P) :
    ∀ᶠ n : ℕ in atTop, ∀ G : Graph n, P n G → 1/(2*(n:ℝ)^2) ≤ gap G 1 := by
  filter_upwards [eventually_gt_atTop (0:ℕ),mode_uniform hc hδ hu he] with n hn hm G hg
  letI : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
  apply gap_one_of_log
  by_contra! h
  have ht : ∀ᶠ t in 𝓝[>] (0:ℝ), Real.log n < logInverseBirthGap G t :=
    ((logInverseBirthGap_lipschitz G).continuous.continuousAt.tendsto.mono_left
      nhdsWithin_le_nhds).eventually (lt_mem_nhds h)
  have h₁ : ∀ᶠ t in 𝓝[>] (0:ℝ), t < b :=
    (gt_mem_nhds hb).filter_mono nhdsWithin_le_nhds
  have h₂ : ∀ᶠ t in 𝓝[>] (0:ℝ), t < B-δ :=
    (gt_mem_nhds (sub_pos.mpr hs)).filter_mono nhdsWithin_le_nhds
  have h₃ : ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < t := self_mem_nhdsWithin
  obtain ⟨t,hx,h₁',h₂',h₃'⟩ := (ht.and (h₁.and (h₂.and h₃))).exists
  obtain ⟨f,hf,hf',_,hstep⟩ := normalized_gap_eigenfunction G (exp_pos t)
  have heig : ∀ x, step (heatBath G (exp t)) f x = (1-gap G (exp t))*f x := by
    rw [Small.gap_bridge]
    exact hstep
  have hp := (hm t _ _ ⟨⟨h₃',h₁'.le⟩,G,hg,tiny_gap G hx,f,hf,hf',heig,rfl,rfl⟩).1
  linarith only [hp,h₂']

theorem gap_one_of_short :
    ∀ᶠ d : ℕ in atTop, ∀ s B, Scale d s → Turn d s B →
    ∀ P : ∀ m, Graph m → Prop,
      ProfileSubsequence d s (shortEnd d) (power d (-0.2405)) P →
      ∀ᶠ n : ℕ in atTop, ∀ G : Graph n, P n G → 1/(2*(n:ℝ)^2) ≤ gap G 1 := by
  filter_upwards [large_degree,fast_window_contains_one,shifts_small zero_lt_one,
    eventually_gt_atTop (1:ℕ)] with d hd h₁ h₂ h₃ s B hs hB P hp
  obtain ⟨a,ha⟩ := critical_exists hd.1 hd.2 hs hB
  have hd' : (1:ℝ) < d := by exact_mod_cast h₃
  have hδ : power d (-0.2405) < power d (-0.24) :=
    Real.rpow_lt_rpow_of_exponent_lt hd' (by norm_num)
  have hL : 1 < L d := by linarith only [hd.2]
  have hu := h₂ s B hs hB (shortEnd d) (min_le_right _ _) _ (Or.inl rfl)
  have ht : 0 < shortEnd d := lt_min
    (div_pos (mul_pos (by norm_num) (Real.log_pos hL)) (by linarith)) (Real.log_pos (by norm_num))
  exact gap_one_of_modes ha hu.1 (hδ.trans_le (h₁ s B hs hB)) ht hu.2.2 hp

end
end Transition
#print axioms Transition.gap_one_of_short
