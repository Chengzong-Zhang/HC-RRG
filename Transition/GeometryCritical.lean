import Transition.GeometrySmallGraph

namespace Transition
open Real Filter Finset P8Hardcore
noncomputable section
open Classical
variable {n d : ℕ} {C t : ℝ}

theorem critical_cut_transfer {G : Graph n}
    (hL : 1 ≤ L d) (hn : 0 < n) (hd : 0 < d) (ht : 0 < t) (ht' : t ≤ 1)
    (hc : SmallCut d n G) (hb : LargeCut d t n G) :
    CriticalCut 1000 t d G := by
  intro S T
  have hm : 0 ≤ t*S.card*T.card/N n d := by unfold N; positivity
  rcases le_total ((S.card:ℝ)+T.card) (N n d) with hs|hs
  · refine ((cut_small_transfer hc hL S T hs).trans ?_).trans (le_add_of_nonneg_left hm)
    have hl : 0 ≤ L d := by linarith
    exact mul_le_mul_of_nonneg_right
      (le_mul_of_one_le_right (by positivity) ((one_le_inv₀ ht).mpr ht')) (by positivity)
  · have h := hb S T hs
    rw [show cutMean n d S.card T.card = (S.card:ℝ)*T.card/N n d by
      unfold cutMean N; field_simp; ring] at h
    rw [show t*S.card*T.card/N n d = t*((S.card:ℝ)*T.card/N n d) by ring]
    exact h

theorem critical_cut_whp (hL : 1 ≤ L d) (hd : 0 < d) (ht : 0 < t) (ht' : t ≤ 1) :
    WithHighProbabilityDegree d (fun _ G => CriticalCut 1000 t d G) := by
  refine whp_pair (cut_small_whp hd hL) (cut_large_whp ht ht' hL hd) ?_
  exact fun _ hdn _ hc hb => critical_cut_transfer hL (hd.trans hdn) hd ht ht' hc hb

def CriticalCuts (C : ℝ) (d : ℕ) (G : Graph n) :=
  let β := jointSmall C / 10000
  ∀ t : ℝ, t = 1/2 ∨ t = power d (-β/2) ∨ t = power d (-β/4) →
    CriticalCut C t d G

theorem critical_cuts_whp :
    ∀ᶠ d : ℕ in atTop, WithHighProbabilityDegree d (fun _ G => CriticalCuts 1000 d G) := by
  filter_upwards [large_degree] with d hd
  have hL : 1 ≤ L d := by linarith [hd.2]
  have hd' : 1 ≤ (d:ℝ) := by exact_mod_cast hd.1
  have haux (x : ℝ) (hx : x ≤ 0) :
      WithHighProbabilityDegree d (fun _ G => CriticalCut 1000 (power d x) d G) :=
    critical_cut_whp hL hd.1 (by unfold power; exact Real.rpow_pos_of_pos (by linarith) _)
      (Real.rpow_le_one_of_one_le_of_nonpos hd' hx)
  let β := jointSmall 1000 / 10000
  have hβ : 0 < β := by unfold β jointSmall; positivity
  have hpair : WithHighProbabilityDegree d (fun _ G =>
      CriticalCut 1000 (power d (-β/2)) d G ∧ CriticalCut 1000 (power d (-β/4)) d G) :=
    whp_pair (haux (-β/2) (by linarith)) (haux (-β/4) (by linarith))
      (fun _ _ _ h k => ⟨h,k⟩)
  refine whp_pair (critical_cut_whp hL hd.1 (by norm_num : (0:ℝ)<1/2) (by norm_num)) hpair ?_
  intro n _ G h₁ h₂
  unfold CriticalCuts
  dsimp only
  rintro t (rfl|rfl|rfl)
  · exact h₁
  · exact h₂.1
  · exact h₂.2

end
end Transition
#print axioms Transition.critical_cuts_whp

