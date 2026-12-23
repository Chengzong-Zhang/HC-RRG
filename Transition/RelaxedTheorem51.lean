import Transition.RelaxedAnchorCoarse
import Transition.LayerProfileProved
import Transition.RelaxedOutcomes
namespace Transition.Relaxed
open Real P8Hardcore Filter
noncomputable section
open Classical

variable {n d : ℕ} (G : Graph n) {s C D v b β : ℝ}

theorem coarse_cut_at (hb : Budget n d C v) (hs : Scale d s) (ht : Turn d s β)
    (hlo : β+v ≤ b) (hhi : b ≤ Real.log 1.05)
    (ha : ∃ U : State G, U.val.card = coarseSize n d s)
    (hz₀ : exp (10*(N n d*L d)) ≤ partition G (fun _ => 1))
    (hc : coarseLayers G d s D) (herr : D*power d (-0.302) ≤ height d v/160) :
    ThinCut (law G (exp b)) (fun X Y =>
      (((X.val \ Y.val).card + (Y.val \ X.val).card : ℕ) : ℝ) ≤
        (1/20) * Real.sqrt (v/L d) * N n d)
      ((1/320) * N n d * height d v) := by
  obtain ⟨S,hsize⟩ := ha
  have hw := coarse_band hb hs (Or.inl ⟨rfl,ht⟩) hlo hhi herr G hc S hsize
  have hz : 1 ≤ exp b := one_le_exp_iff.mpr (by linarith [hb.hv,ht.1])
  have hzu := (exp_le_exp.mpr hhi).trans (exp_log (by norm_num : (0:ℝ)<1.05)).le
  have hm : (S.val.card:ℝ) ≤ 2*L d*N n d := hsize ▸ coarse_upper hb hs
  have hsmall := small_basin G S hb (Fintype.card_fin n) hz hzu
    (hz₀.trans (partition_mono G hz)) hm
  rw [show (1/20:ℝ) * Real.sqrt (v/L d) * N n d = stripRadius d v * N n d/2 by
    unfold stripRadius; ring,
    show (1/320:ℝ)*N n d*height d v = N n d*height d v/320 by ring]
  exact concrete_cut G _ _ _ (band_thin G S hb (exp_pos b)
    (fun j hj => (hsmall j hj).trans (tiny hb)) hw)

theorem theorem51_proved : Theorem51 := by
  obtain ⟨D,hD,hA⟩ := profile41_proved
  refine ⟨thresholds_proved,ordered_thresholds,turn_expansion_proved,?_⟩
  filter_upwards [coarse_anchors_proved,hA,graph_estimates_proved,large_degree,coarse_errors hD] with d hF ha hb hd he
  obtain ⟨m,hm⟩ := eventually_atTop.1 (budget_size hd.1 (by linarith [hd.2]))
  have h1 := whp_pair hF ha (C:=fun n H =>
    (∀ s, Scale d s → ∃ U : State H, U.val.card = coarseSize n d s) ∧
    (∀ s, Scale d s → coarseLayers H d s D)) (fun _ _ _ x y => ⟨x,y⟩)
  have h2 := whp_pair h1 hb (C:=fun n H =>
    (∀ s, Scale d s → ∃ U : State H, U.val.card = coarseSize n d s) ∧
    (∀ s, Scale d s → coarseLayers H d s D) ∧
    (∀ s, Scale d s → graphBounds H d s ∧ lowerSize H d s))
    (fun _ _ _ x y => ⟨x.1,x.2,y⟩)
  intro ε hε
  obtain ⟨l,hl⟩ := h2 ε hε
  refine ⟨max m l,fun n hn hp hdn => ?_⟩
  obtain ⟨hsz,hbig⟩ := hm n ((le_max_left _ _).trans hn)
  haveI : NeZero n := ⟨(hd.1.trans hdn).ne'⟩
  have hn' : 0 < N n d :=
    div_pos (Nat.cast_pos.mpr (hd.1.trans hdn)) (Nat.cast_pos.mpr hd.1)
  refine le_trans (hl n ((le_max_right _ _).trans hn) hp hdn) (prob_mono ?_)
  intro H hh s hs v hv hu
  have hbudget := budget hd.1 hd.2 hn' zero_lt_one
    ((coarse_width hd.1 hd.2).trans hv) hu hsz hbig
  obtain ⟨hbound,hsize⟩ := hh.2.2 s hs
  have hcoarse := hh.2.1 s hs
  obtain ⟨herr,hex⟩ := he v hv
  constructor
  · intro β ht b hlo hhi P hk hstat hstep
    have hcut := coarse_cut_at H hbudget hs ht hlo hhi (hh.1 s hs) hbound.1 hcoarse herr
    simpa only [neg_mul] using thin_cut_slow (probability_law H (exp_pos b)) hk hstat hstep hcut
  · exact fun β ht b hlo hhi =>
      coarse_start H hbudget hs ht hlo hhi hbound.1 hcoarse herr hex hsize

end
end Transition.Relaxed

#print axioms Transition.Relaxed.anchor_second
#print axioms Transition.Relaxed.anchor_heavy
#print axioms Transition.Relaxed.switch_tail
#print axioms Transition.Relaxed.coarse_anchors_proved
#print axioms Transition.Relaxed.theorem51_proved
