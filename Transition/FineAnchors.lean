import Transition.FineMove
import Transition.Anchors
namespace Transition.Fine
open Real Filter P8Hardcore
noncomputable section
open Classical
variable {d : ℕ} {s : ℝ}

theorem fine_at_scale (hd : 0 < d) (hl : 100000000 ≤ L d) (hs : Scale d s) :
    WithHighProbabilityDegree d fun n G =>
      ∃ S : State G, S.val.card = anchorSize n d s true := by
  have hd' : (1:ℝ) ≤ d := by exact_mod_cast hd
  have hd1 : (1:ℝ) < d := by
    have h := Real.log_le_sub_one_of_pos (show 0 < (d:ℝ) by positivity)
    unfold L at hl
    linarith
  obtain ⟨u,hu,hu',_⟩ := scale_exists_bounds hd hl
  rw [scale_unique hd hu hs] at hu'
  have he : power d (-0.70) < power d (-(2/3)) :=
    Real.rpow_lt_rpow_of_exponent_lt hd1 (by norm_num)
  have hu₁ : power d (-(2/3)) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hd' (by norm_num)
  have he₁ : 0 < power d (-0.70) := by unfold power; positivity
  let p := (s-power d (-0.70))/d
  let q := (s-power d (-(2/3)))/d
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
  refine fine_move_whp hd (fun n => ⌊p*n⌋₊) (fun n => anchorSize n d s true) ha ha' ?_
  filter_upwards [precise_eventually hd hl,eventually_gt_atTop (0:ℕ),
    (tendsto_natCast_atTop_atTop (R:=ℝ)).eventually
      (eventually_ge_atTop (1/(4*a)))] with n hprec hn hn'
  have hn0 : 0 < (n:ℝ) := by positivity
  have hlarge := (div_le_iff₀ (by positivity : 0 < 4*a)).mp hn'
  have hc : anchorSize n d s true = ⌊q*n⌋₊ := by
    simp only [anchorSize,if_true,q,N]
    congr 1
    ring
  have hhi := Nat.floor_le (mul_nonneg (hq.trans hpq).le hn0.le)
  have hlo := Nat.lt_floor_add_one (p*n)
  have haeq : p*n = q*n + 8*(a*n) := by unfold a; ring
  have hlo' : 0 < (⌊p*n⌋₊:ℝ) := by linarith [mul_pos hq hn0]
  constructor
  · refine ⟨fine_scale hd hl hs (div_pos hlo' hn0) ?_,?_,hprec⟩
    · have h1 := mul_le_mul_of_nonneg_left ((div_le_iff₀ hn0).mpr hhi) (by positivity : 0 ≤ (d:ℝ))
      exact h1.trans_eq (mul_div_cancel₀ _ (by positivity : (d:ℝ) ≠ 0))
    · have hq' : (d:ℝ)*q = s-power d (-(2/3)) :=
        mul_div_cancel₀ _ (by positivity : (d:ℝ) ≠ 0)
      have hv : 1.9*L d ≤ (d:ℝ)*q := by linarith
      have hq'' : q*n ≤ (⌊p*n⌋₊:ℝ) := by linarith
      linarith only [mul_le_mul_of_nonneg_right hv hn0.le,
        mul_le_mul_of_nonneg_left hq'' (Nat.cast_nonneg (α:=ℝ) d)]
  · rw [hc]
    linarith [Nat.floor_le (mul_nonneg hq.le hn0.le)]

theorem fine_anchors_proved : FineAnchors := by
  filter_upwards [large_degree] with d hd
  obtain ⟨s,hs,_⟩ := scale_exists_bounds hd.1 hd.2
  intro ε hε
  obtain ⟨m,hm⟩ := fine_at_scale hd.1 hd.2 hs ε hε
  refine ⟨m, fun n hn he hdn => (hm n hn he hdn).trans (prob_mono ?_)⟩
  intro G hG u hu
  rw [scale_unique hd.1 hu hs]
  have horder : anchorSize n d s false ≤ anchorSize n d s true := by
    simp only [anchorSize,Bool.false_eq_true,if_false,if_true]
    exact Nat.floor_mono (mul_le_mul_of_nonneg_right (sub_le_sub_left (fine_order hd.1 hd.2) s)
      (by unfold N; positivity))
  refine ⟨horder,?_⟩
  intro σ
  cases σ
  · obtain ⟨S,hS⟩ := hG
    obtain ⟨U,hU,hcard⟩ := Finset.exists_subset_card_eq (s:=S.val) (horder.trans hS.ge)
    exact ⟨⟨U,S.property.mono (fun _ h => hU h)⟩,hcard⟩
  · exact hG

end
end Transition.Fine
#print axioms Transition.Fine.fine_anchors_proved
