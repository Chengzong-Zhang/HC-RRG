import Transition.Clock
import Transition.Threshold
namespace Transition
open P8Hardcore Real Filter
open scoped Topology
noncomputable section
open Classical

theorem whp_pair {d : ℕ} {A B C : ∀ n, Graph n → Prop}
    (ha : WithHighProbabilityDegree d A) (hb : WithHighProbabilityDegree d B)
    (hc : ∀ n, d < n → ∀ G, A n G → B n G → C n G) :
    WithHighProbabilityDegree d C := by
  intro ε hε
  obtain ⟨m,hm⟩ := ha (ε/2) (by positivity)
  obtain ⟨k,hk⟩ := hb (ε/2) (by positivity)
  refine ⟨max m k,fun n hn he hd => ?_⟩
  have ha' := hm n (le_trans (le_max_left _ _) hn) he hd
  have hb' := hk n (le_trans (le_max_right _ _) hn) he hd
  apply le_trans _ (prob_mono (d:=d) (A:=fun G => A n G ∧ B n G)
    (fun G h => hc n hd G h.1 h.2))
  let X := Finset.univ.filter fun G : RegularGraph d n => A n G.val
  let Y := Finset.univ.filter fun G : RegularGraph d n => B n G.val
  have hc' : ((X.card:ℝ) + Y.card) ≤ Fintype.card (RegularGraph d n) + ((X ∩ Y).card : ℝ) := by
    exact_mod_cast (show X.card + Y.card ≤ Fintype.card (RegularGraph d n) + (X ∩ Y).card by
      rw [← Finset.card_union_add_card_inter]
      exact Nat.add_le_add_right (Finset.card_le_univ _) _)
  have hi : (@Finset.filter (RegularGraph d n) (fun G => A n G.val ∧ B n G.val)
      (fun _ => Classical.propDecidable _) Finset.univ) = X ∩ Y := by
    ext G
    simp [X,Y]
  unfold uniformProb at ha' hb' ⊢
  rw [hi]
  have hu := div_le_div_of_nonneg_right hc' (Nat.cast_nonneg (α:=ℝ) (Fintype.card (RegularGraph d n)))
  rw [add_div,add_div] at hu
  have h1 : (Fintype.card (RegularGraph d n):ℝ) / Fintype.card (RegularGraph d n) ≤ 1 :=
    div_self_le_one _
  change 1-ε/2 ≤ (X.card:ℝ) / Fintype.card (RegularGraph d n) at ha'
  change 1-ε/2 ≤ (Y.card:ℝ) / Fintype.card (RegularGraph d n) at hb'
  linarith

theorem fixed_error (C b : ℝ) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ d : ℕ in atTop, C * (1 + b * Real.log (L d)) ≤ ε * L d := by
  have hl : Tendsto L atTop atTop := Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have ht : Tendsto (fun d => Real.log (L d) / L d) atTop (𝓝 0) :=
    Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp hl
  have hi : Tendsto (fun d => 1 / L d) atTop (𝓝 0) := by
    simp only [one_div]
    exact hl.inv_tendsto_atTop
  have h0 : Tendsto (fun d => C * (1 / L d + b * (Real.log (L d) / L d))) atTop (𝓝 0) := by
    simpa using (hi.add (ht.const_mul b)).const_mul C
  filter_upwards [hl.eventually (eventually_gt_atTop 0), h0.eventually (gt_mem_nhds he)]
    with d hd hh
  apply (div_le_iff₀ hd).mp
  simpa only [mul_div_assoc,add_div] using le_of_lt hh

theorem fixed_slow_of_compact (h : Theorem201) : FixedSlow := by
  intro z hz r hr hri
  obtain ⟨c,hc,hs⟩ := h.2 z hz r hr hri
  obtain ⟨C,_,ht⟩ := h.1 z hz
  refine ⟨c,hc,fun R hR => ?_⟩
  filter_upwards [hs,ht,large_degree,
    fixed_error C (Real.log z) (sub_pos.mpr hri),
    fixed_error C (Real.log z) (sub_pos.mpr hR)] with d h1 h2 hd he hf
  apply whp_pair h1 h2
  intro n hn G hm hu
  have hz' : 0 < z := by linarith
  obtain ⟨_,t,hfirst,htpos,hclose,_⟩ := hu z hz.le le_rfl
  rw [Real.exp_log hz'] at hfirst
  refine ⟨hm,t,hfirst,?_⟩
  have hN : 0 < N n d := by
    have hdn := hd.1
    have hn' : 0 < n := by omega
    unfold N
    positivity
  have htp : 0 < (t:ℝ) := by positivity
  obtain ⟨lo,hi⟩ := abs_le.mp hclose
  rw [← Real.le_log_iff_exp_le htp, ← Real.log_le_iff_le_exp htp]
  have a := (le_div_iff₀ hN).mp (show r * L d ≤ Real.log t / N n d by linarith)
  have b := (div_le_iff₀ hN).mp (show Real.log t / N n d ≤ R * L d by linarith)
  constructor <;> linarith

theorem fixed_of_fast_and_compact (h12 : Theorem12) (h20 : Theorem201) : Theorem11 :=
  ⟨fast_of_window h12 fast_window_contains_one, fixed_slow_of_compact h20⟩

theorem original_of_window (h12 : Theorem12) : P8Positive :=
  p8_of_fast (fast_of_window h12 fast_window_contains_one)
end
end Transition
