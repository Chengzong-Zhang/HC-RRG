import Transition.RelaxedAnchorMove
import Transition.RelaxedCoarse
namespace Transition.Relaxed
open Real Filter P8Hardcore
noncomputable section
open Classical
variable {d : ℕ} {s : ℝ}

theorem coarse_at_scale (hd : 0 < d) (hl : 100000000 ≤ L d) (hs : Scale d s) :
    WithHighProbabilityDegree d fun n G =>
      ∃ S : State G, S.val.card = coarseSize n d s := by
  have hd' : (1:ℝ) ≤ d := by exact_mod_cast hd
  have hd1 : (1:ℝ) < d := by
    have h := Real.log_le_sub_one_of_pos (show 0 < (d:ℝ) by positivity)
    unfold L at hl
    linarith
  obtain ⟨u,hu,hu',_⟩ := scale_exists_bounds hd hl
  rw [scale_unique hd hu hs] at hu'
  have he : power d (-0.35) < power d (-0.33) :=
    Real.rpow_lt_rpow_of_exponent_lt hd1 (by norm_num)
  have hu₁ : power d (-0.33) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hd' (by norm_num)
  have he₁ : 0 < power d (-0.35) := by unfold power; positivity
  let p := (s-power d (-0.35))/d
  let q := (s-power d (-0.33))/d
  let a := (p-q)/8
  have hpq : q < p := div_lt_div_of_pos_right (by linarith) (by positivity)
  have hq : 0 < q := div_pos (by linarith) (by positivity)
  have ha : 0 < a := by unfold a; linarith
  have ha' : a ≤ 1 := by
    unfold a p q
    rw [← sub_div]
    apply (div_le_iff₀ (by norm_num : (0:ℝ)<8)).mpr
    rw [div_le_iff₀ (by positivity : 0 < (d:ℝ))]
    linarith
  refine anchor_move_whp hd (fun n => ⌊p*n⌋₊) (fun n => coarseSize n d s) ha ha' ?_
  filter_upwards [eventually_gt_atTop (0:ℕ),
    (tendsto_natCast_atTop_atTop (R:=ℝ)).eventually
      (eventually_ge_atTop (1/(4*a)))] with n hn hn'
  have hn0 : 0 < (n:ℝ) := by positivity
  have hlarge := (div_le_iff₀ (by positivity : 0 < 4*a)).mp hn'
  have hc : coarseSize n d s = ⌊q*n⌋₊ := by
    unfold coarseSize q N
    congr 1
    ring
  have hhi := Nat.floor_le (mul_nonneg (hq.trans hpq).le hn0.le)
  have hlo := Nat.lt_floor_add_one (p*n)
  have haeq : p*n = q*n + 8*(a*n) := by unfold a; ring
  have hlo' : 0 < (⌊p*n⌋₊:ℝ) := by linarith [mul_pos hq hn0]
  constructor
  · refine rate_scale hd hl hs (div_pos hlo' hn0) ?_
    have h1 := mul_le_mul_of_nonneg_left ((div_le_iff₀ hn0).mpr hhi) (by positivity : 0 ≤ (d:ℝ))
    exact h1.trans_eq (mul_div_cancel₀ _ (by positivity : (d:ℝ) ≠ 0))
  · rw [hc]
    linarith [Nat.floor_le (mul_nonneg hq.le hn0.le)]

theorem coarse_anchors_proved :
    ∀ᶠ d : ℕ in atTop, WithHighProbabilityDegree d fun n G =>
      ∀ s, Scale d s → ∃ S : State G, S.val.card = coarseSize n d s := by
  filter_upwards [large_degree] with d hd
  obtain ⟨s,hs,_⟩ := scale_exists_bounds hd.1 hd.2
  intro ε hε
  obtain ⟨m,hm⟩ := coarse_at_scale hd.1 hd.2 hs ε hε
  refine ⟨m, fun n hn he hdn => (hm n hn he hdn).trans (prob_mono ?_)⟩
  intro G hG u hu
  rwa [scale_unique hd.1 hu hs]

end
end Transition.Relaxed
