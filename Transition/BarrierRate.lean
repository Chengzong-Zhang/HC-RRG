import Transition.BarrierCompact
import Transition.BarrierAdjustment
namespace Transition
noncomputable section
open Classical P8Hardcore Real Filter Set MeasureTheory
open scoped Topology

def shortEnd (d : ℕ) := min (5 * Real.log (L d)/L d) (Real.log 1.05)

def gapEstimate {n : ℕ} (G : Graph n) (d : ℕ) (s B c b : ℝ) :=
  Real.log (1/gap G (exp b)) / N n d ≤
    barrier d s (b+shift d c b) + 3*shift d c b * max (b-B+shift d c b) 0 +
      timeAdjustment d n

theorem integrate_profiles {c : ℝ} (hc : 0 < c) :
    ∀ᶠ d : ℕ in atTop, ∀ s B, Scale d s → Turn d s B →
    ∀ good : ∀ n, Graph n → Prop,
    ProfileSubsequence d s (shortEnd d) (power d (-0.2405)) good →
    ProfileSubsequence d s (Real.log 1.05) (power d (-2*c)) good →
    ∀ᶠ n : ℕ in atTop, ∀ G : Graph n, good n G → 1/(2*(n:ℝ)^2) ≤ gap G 1 →
    ∀ b : ℝ, 0 ≤ b → b ≤ Real.log 1.05 → gapEstimate G d s B c b := by
  filter_upwards [large_degree,shifts_small hc] with d hd h s B hs hB good hS hL
  obtain ⟨a,ha⟩ := critical_exists hd.1 hd.2 hs hB
  have h1 := h s B hs hB (shortEnd d) (min_le_right _ _) _ (Or.inl rfl)
  have h2 := h s B hs hB (Real.log 1.05) le_rfl _ (Or.inr rfl)
  filter_upwards [eventually_gt_atTop (0:ℕ),
    occupation_uniform ha h1.1 h1.2.2 hS,occupation_uniform ha h2.1 h2.2.2 hL]
    with n hn h1' h2' G hg h0 b hb hhi
  letI : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
  have hδ : shift d c b = power d (-0.2405) ∨ shift d c b = power d (-2*c) := by
    unfold shift
    split <;> simp
  have h3 := h s B hs hB b hhi _ hδ
  have he : occupationControl G d s B b (shift d c b) := by
    unfold shift
    split
    · next h' => exact h1' G hg b (le_min h' hhi)
    · exact h2' G hg b hhi
  have hw := gap_barrier_bound hd.1 hd.2 hs h3.1.le h3.2.1 hb
      (by linarith [h3.2.2]) (initial_gap G h0) he
  have hlog : Real.log (1+exp b) ≤ 2 := by
    have hu := (Real.exp_le_exp.mpr hhi).trans_eq (Real.exp_log (by norm_num))
    linarith [Real.log_le_sub_one_of_pos (by positivity : 0 < 1+exp b)]
  exact hw.trans (add_le_add le_rfl
    (div_le_div_of_nonneg_right (add_le_add le_rfl hlog) (by unfold N; positivity)))

/-- The missing graph input is stated only in terms of the two scaled
occupation limits and the initial gap. No derivatives or rate estimates. -/
def SpectralProfileInput (c : ℝ) :=
  ∀ᶠ d : ℕ in atTop, ∀ s B, Scale d s → Turn d s B →
  ∃ good : ∀ n, Graph n → Prop,
    WithHighProbabilityDegree d (fun n G => good n G ∧ 1/(2*(n:ℝ)^2) ≤ gap G 1) ∧
    ProfileSubsequence d s (shortEnd d) (power d (-0.2405)) good ∧
    ProfileSubsequence d s (Real.log 1.05) (power d (-2*c)) good

theorem gap_estimate_whp {c : ℝ} (hc : 0 < c) (he : SpectralProfileInput c) :
    ∀ᶠ d : ℕ in atTop, WithHighProbabilityDegree d fun _ G =>
      ∀ s B, Scale d s → Turn d s B →
      ∀ b : ℝ, 0 ≤ b → b ≤ Real.log 1.05 → gapEstimate G d s B c b := by
  filter_upwards [thresholds_proved,he,integrate_profiles hc] with d ht hi h
  obtain ⟨s,hs,hss⟩ := ht.1
  obtain ⟨B,hB,hBB⟩ := ht.2 s hs
  obtain ⟨good,hg,hs',hl'⟩ := hi s B hs hB
  obtain ⟨M,hm⟩ := eventually_atTop.mp (h s B hs hB good hs' hl')
  intro ε hε
  obtain ⟨K,hK⟩ := hg ε hε
  refine ⟨max K M,fun n hn hev hd => (hK n ((le_max_left _ _).trans hn) hev hd).trans
    (prob_mono fun G hG => ?_)⟩
  intro t b ht hb
  have et := hss t ht
  subst t
  have eb := hBB b hb
  subst b
  exact hm n ((le_max_right _ _).trans hn) G hG.1 hG.2

end
end Transition
#print axioms Transition.gap_estimate_whp
