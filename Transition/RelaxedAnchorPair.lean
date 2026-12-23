import Transition.RelaxedAnchorSeparated
namespace Transition.Relaxed
open Real Filter Finset P8Hardcore
noncomputable section
open Classical
variable {d n : ℕ} {s : ℝ}

theorem separated_at_scale (hd : 0 < d) (hl : 100000000 ≤ L d) (hs : Scale d s) :
    WithHighProbabilityDegree d fun n G => separated G (coarseSize n d s) := by
  have hd' : (0:ℝ) < d := by positivity
  have hd1 : (1:ℝ) < d := by
    have h := Real.log_le_sub_one_of_pos hd'
    unfold L at hl
    linarith
  obtain ⟨u,hu,hu',_⟩ := scale_exists_bounds hd hl
  rw [scale_unique hd hu hs] at hu'
  have he : power d (-0.35) < power d (-0.33) :=
    Real.rpow_lt_rpow_of_exponent_lt hd1 (by norm_num)
  have hu₁ : power d (-0.33) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hd1.le (by norm_num)
  have he₁ : 0 < power d (-0.35) := by unfold power; positivity
  let p := (s-power d (-0.35))/d
  let q := (s-power d (-0.33))/d
  let a := (p-q)/8
  have hpq : q < p := div_lt_div_of_pos_right (by linarith) hd'
  have hq : 0 < q := div_pos (by linarith) hd'
  have hp := hq.trans hpq
  have ha : 0 < a := by unfold a; linarith
  have hL : L d/d ≤ q := div_le_div_of_nonneg_right (by linarith) hd'.le
  have hP : d*p = s-power d (-0.35) := mul_div_cancel₀ _ hd'.ne'
  have hQ : d*q = s-power d (-0.33) := mul_div_cancel₀ _ hd'.ne'
  have hQ₂ : p ≤ 2*q := by apply le_of_mul_le_mul_left _ hd'; linarith
  have hscale := rate_scale hd hl hs hp hP.le
  have hsmall : p ≤ 0.001 := by linarith only [hscale.tiny,hscale.size]
  have hsep : 40*p^2 ≤ q/2 := by linarith [mul_le_mul_of_nonneg_right hsmall hp.le]
  refine separated_whp hd hl hs (fun n => ⌊p*n⌋₊) (fun n => coarseSize n d s) ?_
  filter_upwards [eventually_gt_atTop (0:ℕ),switch_sublinear ha
      (show 0 < switchRadius d 0 by unfold switchRadius; positivity),
    (tendsto_natCast_atTop_atTop (R:=ℝ)).eventually (eventually_ge_atTop (1/(4*a))),
    (tendsto_natCast_atTop_atTop (R:=ℝ)).eventually (eventually_ge_atTop (2/q))]
    with n hn hsub hn' hn''
  have hn0 : 0 < (n:ℝ) := by positivity
  have hlarge := (div_le_iff₀ (by positivity : 0 < 4*a)).mp hn'
  have hlarge' := (div_le_iff₀ hq).mp hn''
  have hc : coarseSize n d s = ⌊q*n⌋₊ := by unfold coarseSize q N; congr 1; ring
  have hhi := Nat.floor_le (mul_nonneg hp.le hn0.le)
  have hlo := Nat.lt_floor_add_one (p*n)
  have haeq : p*n = q*n + 8*(a*n) := by unfold a; ring
  have hw : (⌊p*n⌋₊:ℝ)/n ≤ p := (div_le_iff₀ hn0).mpr hhi
  rw [hc]
  refine ⟨hL.trans ((le_div_iff₀ hn0).mpr (by linarith)),hw,?_,?_⟩
  · linarith [Nat.floor_le (mul_nonneg hq.le hn0.le)]
  · have hh := pow_le_pow_left₀ (by positivity) hw 2
    have h₁ : 40*((⌊p*n⌋₊:ℝ)/n)^2 ≤ q/2 := by linarith only [hh,hsep]
    linarith [Nat.lt_floor_add_one (q*n),mul_le_mul_of_nonneg_right h₁ hn0.le]

theorem separated_proved :
    ∀ᶠ d : ℕ in atTop, WithHighProbabilityDegree d fun n G =>
      ∀ s, Scale d s → separated G (coarseSize n d s) := by
  filter_upwards [large_degree] with d hd
  obtain ⟨s,hs,_⟩ := scale_exists_bounds hd.1 hd.2
  intro ε hε
  obtain ⟨m,hm⟩ := separated_at_scale hd.1 hd.2 hs ε hε
  refine ⟨m,fun n hn he hdn => (hm n hn he hdn).trans (prob_mono ?_)⟩
  intro G hG u hu
  rwa [scale_unique hd.1 hu hs]

end
end Transition.Relaxed
#print axioms Transition.Relaxed.separated_proved
