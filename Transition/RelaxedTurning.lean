import Transition.RelaxedInputs
import Transition.GeometryExpansion
namespace Transition.Relaxed
open Real P8Hardcore Filter
noncomputable section
open Classical

variable {n d : ℕ} (G : Graph n) {s C D v b β : ℝ}

theorem coarse_width (hd : 0 < d) (hl : 100000000 ≤ L d) :
    1000*((1:ℝ)+1)*width d ≤ power d (-0.2) := by
  have hl' : 1 ≤ L d := by linarith
  have hp : 0 < L d := by linarith
  have hd' : 0 < (d:ℝ) := by positivity
  have h1 := Real.log_nonneg hl'
  unfold width power
  rw [← Real.log_le_log_iff (by positivity) (by positivity),Real.log_mul (by norm_num)
    (by positivity),Real.log_mul (by positivity : (d:ℝ)^(-(1/3):ℝ) ≠ 0) (by positivity),Real.log_rpow hp,
    Real.log_rpow hd',Real.log_rpow hd',show Real.log d = L d from rfl]
  have hh := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2000)
  norm_num
  linarith only [hh,h1,hl]

theorem coarse_cut (hb : Budget n d C v) (hs : Scale d s) (ht : Turn d s β)
    (hlo : β+v ≤ b) (hhi : b ≤ Real.log 1.05)
    (ha : ∃ U : State G, U.val.card = anchorSize n d s false)
    (hz₀ : exp (10*(N n d*L d)) ≤ partition G (fun _ => 1))
    (hc : coarseLayers G d s D) (herr : D*power d (-0.302) ≤ height d v/160) :
    ThinCut (law G (exp b)) (fun X Y =>
      (((X.val \ Y.val).card + (Y.val \ X.val).card : ℕ) : ℝ) ≤
        (1/20) * Real.sqrt (v/L d) * N n d)
      ((1/320) * N n d * height d v) := by
  obtain ⟨U,hU⟩ := ha
  obtain ⟨T,hT,hS⟩ := Finset.exists_subset_card_eq ((coarse_smaller hb s).trans hU.ge)
  let S : State G := ⟨T,U.property.mono (fun _ h => hT h)⟩
  have hsize : S.val.card = coarseSize n d s := hS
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

theorem coarse_start [NeZero n] (hb : Budget n d C v) (hs : Scale d s) (ht : RelaxTurn d s β)
    (hlo : β+v ≤ b) (hhi : b ≤ Real.log 1.05)
    (hz₀ : exp (10*(N n d*L d)) ≤ partition G (fun _ => 1))
    (hc : coarseLayers G d s D) (herr : D*power d (-0.302) ≤ height d v/160)
    (hex : 2*power d (-0.33) ≤ height d v/320) (ha : lowerSize G d s)
    (X : State G) (hx : coarseSize n d s ≤ X.val.card) :
    1 - exp (-(1/320) * N n d * height d v) ≤
      distAt G (exp b) ⌈exp ((1/320) * N n d * height d v)⌉₊ X := by
  obtain ⟨T,hT,hS⟩ := Finset.exists_subset_card_eq hx
  let S : State G := ⟨T,X.property.mono (fun _ h => hT h)⟩
  have hsize : S.val.card = coarseSize n d s := hS
  have hw := coarse_band hb hs (Or.inr ⟨rfl,ht⟩) hlo hhi herr G hc S hsize
  have hz : 1 ≤ exp b := one_le_exp_iff.mpr (by linarith [hb.hv,ht.1])
  have hzu := (exp_le_exp.mpr hhi).trans (exp_log (by norm_num : (0:ℝ)<1.05)).le
  have hm : (S.val.card:ℝ) ≤ 2*L d*N n d := hsize ▸ coarse_upper hb hs
  have hsmall := small_basin G S hb (Fintype.card_fin n) hz hzu
    (hz₀.trans (partition_mono G hz)) hm
  have hr : ((X.val.card-S.val.card:ℕ):ℝ) ≤ N n d*height d v/320 := by
    rw [hsize]
    linarith [ha X,mul_le_mul_of_nonneg_left hex hb.hn.le]
  rw [Small.dist_bridge,mul_assoc (-(1/320:ℝ)),mul_assoc (1/320:ℝ)]
  exact band_start G S hb hz X hT hr hsmall hw

def Theorem51 : Prop := Thresholds ∧ OrderedThresholds ∧ TurnExpansion ∧
  ∀ᶠ d : ℕ in atTop, WithHighProbabilityDegree d fun n H =>
    ∀ s, Scale d s → ∀ v, power d (-0.2) ≤ v → v ≤ 0.01/L d →
      (∀ β, Turn d s β → ∀ b, β+v ≤ b → b ≤ Real.log 1.05 → boundedSlow H d v b) ∧
      (∀ β, RelaxTurn d s β → ∀ b, β+v ≤ b → b ≤ Real.log 1.05 →
        ∀ X : State H, coarseSize n d s ≤ X.val.card →
          1 - exp (-(1/320)*N n d*height d v) ≤
          distAt H (exp b) ⌈exp ((1/320)*N n d*height d v)⌉₊ X)

theorem theorem51_of_profiles (hf : FineAnchors) (hc : Profile41) (hg : GraphEstimates) :
    Theorem51 := by
  obtain ⟨D,hD,hA⟩ := hc
  refine ⟨thresholds_proved,ordered_thresholds,turn_expansion_proved,?_⟩
  filter_upwards [hf,hA,hg,large_degree,coarse_errors hD] with d hF ha hb hd he
  obtain ⟨m,hm⟩ := eventually_atTop.1 (budget_size hd.1 (by linarith [hd.2]))
  have h1 := whp_pair hF ha (C:=fun n H =>
    (∀ s, Scale d s → ∃ U : State H, U.val.card = anchorSize n d s false) ∧
    (∀ s, Scale d s → coarseLayers H d s D)) (fun _ _ _ x y => ⟨fun s hs => (x s hs).2 false,y⟩)
  have h2 := whp_pair h1 hb (C:=fun n H =>
    (∀ s, Scale d s → ∃ U : State H, U.val.card = anchorSize n d s false) ∧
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
    have hcut := coarse_cut H hbudget hs ht hlo hhi (hh.1 s hs) hbound.1 hcoarse herr
    simpa only [neg_mul] using thin_cut_slow (probability_law H (exp_pos b)) hk hstat hstep hcut
  · exact fun β ht b hlo hhi =>
      coarse_start H hbudget hs ht hlo hhi hbound.1 hcoarse herr hex hsize

theorem theorem51_bridge (hsharp : SharpIndependence) (hc : Profile41)
    (hi : IndependenceUpper) (hz : PartitionLower) : Theorem51 :=
  theorem51_of_profiles (anchors_of_sharp hsharp) hc (graph_estimates hi hz)
end
end Transition.Relaxed
