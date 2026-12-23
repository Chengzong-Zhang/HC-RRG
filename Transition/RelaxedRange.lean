import Transition.RelaxedCarry
import Transition.RelaxedCoarse

namespace Transition.Relaxed
open Real P8Hardcore Filter
noncomputable section
open Classical
variable {d n : ℕ} {s β b C D v t : ℝ} (G : Graph n)

def lowerSize (d : ℕ) (s : ℝ) :=
  ∀ X : State G, ((X.val.card-coarseSize n d s:ℕ):ℝ) ≤ 2*N n d*power d (-0.33)

def Errors (d : ℕ) (D : ℝ) :=
  ∀ t : ℝ, power d (-0.2) ≤ t →
    D*power d (-0.302) ≤ height d t/160 ∧ 2*power d (-0.33) ≤ height d t/320

theorem raise_v (hb : Budget n d C v) (hlo : β + v ≤ b) (hshort : ¬ b ≤ β+power d (-0.1)) :
    ∃ t, v ≤ t ∧ power d (-0.2) ≤ t ∧ β+t ≤ b ∧ Budget n d C t := by
  have hd : (1:ℝ) ≤ d := by exact_mod_cast hb.hd
  have hle : power d (-0.2) ≤ power d (-0.1) :=
    Real.rpow_le_rpow_of_exponent_le hd (by norm_num)
  refine ⟨max v (power d (-0.2)),le_max_left _ _,le_max_right _ _,?_,
    raise_budget hb (le_max_left _ _) (max_le hb.hu (coarse_ceiling hb.hd hb.hl))⟩
  rw [add_max]
  exact max_le hlo (by linarith)

theorem coarse_upper (hb : Budget n d C v) (hs : Scale d s) :
    (coarseSize n d s : ℝ) ≤ 2*L d*N n d :=
  (Nat.cast_le.mpr (coarse_smaller hb s)).trans (anchor_upper hb hs false)

variable [NeZero n]

theorem range_cut (hb : Budget n d C v) (hs : Scale d s) (ht : Turn d s β)
    (hlo : β+v ≤ b) (hhi : b ≤ Real.log 1.05)
    (hg : shortLayers G d s true β C) (hbnd : graphBounds G d s)
    (ha : ∃ U : State G, U.val.card = anchorSize n d s false)
    (hc : coarseLayers G d s D) (herr : Errors d D) :
    ThinCut (law G (exp b)) (fun X Y =>
      (((X.val \ Y.val).card + (Y.val \ X.val).card : ℕ) : ℝ) ≤
        (1/20) * Real.sqrt (v/L d) * N n d)
      ((1/320) * N n d * height d v) := by
  by_cases hshort : b ≤ β+power d (-0.1)
  · exact short_cut G hb hs ht hlo hhi hshort hg hbnd
  obtain ⟨t,hvt,hp,hbt,hbudget⟩ := raise_v hb hlo hshort
  obtain ⟨U,hU⟩ := ha
  obtain ⟨T,hT,hS⟩ := Finset.exists_subset_card_eq ((coarse_smaller hb s).trans hU.ge)
  let S : State G := ⟨T,U.property.mono (fun _ h => hT h)⟩
  have hsize : S.val.card = coarseSize n d s := hS
  have hw := coarse_band hbudget hs (Or.inl ⟨rfl,ht⟩) hbt hhi (herr t hp).1 G hc S hsize
  have hz : 1 ≤ exp b := one_le_exp_iff.mpr (by linarith [hb.hv,ht.1])
  have hzu := (exp_le_exp.mpr hhi).trans (exp_log (by norm_num : (0:ℝ)<1.05)).le
  have hm : (S.val.card:ℝ) ≤ 2*L d*N n d := hsize ▸ coarse_upper hb hs
  have hsmall := small_basin G S hbudget (Fintype.card_fin n) hz hzu
    (hbnd.1.trans (partition_mono G hz)) hm
  have hcut := concrete_cut G _ _ _ (band_thin G S hbudget (exp_pos b)
    (fun j hj => (hsmall j hj).trans (tiny hbudget)) hw)
  refine cut_carry (probability_law G (exp_pos b)) ?_ ?_ hcut
  · intro X Y h
    have hh := mul_le_mul_of_nonneg_right (radius_mono
      (by linarith [hb.hl] : 0 < L d) hvt) hb.hn.le
    unfold stripRadius at *
    exact le_trans h (by linarith)
  · linarith [mul_le_mul_of_nonneg_left (height_mono hb.hv hvt d) hb.hn.le]

theorem range_start (hb : Budget n d C v) (hs : Scale d s) (ht : RelaxTurn d s β)
    (hlo : β+v ≤ b) (hhi : b ≤ Real.log 1.05)
    (hg : shortLayers G d s false β C) (hbnd : graphBounds G d s)
    (hc : coarseLayers G d s D) (herr : Errors d D) (ha : lowerSize G d s)
    (X : State G) (hx : anchorSize n d s false ≤ X.val.card) :
    1 - exp (-(1/320) * N n d * height d v) ≤
      distAt G (exp b) ⌈exp ((1/320) * N n d * height d v)⌉₊ X := by
  by_cases hshort : b ≤ β+power d (-0.1)
  · exact short_start G hb hs ht hlo hhi hshort hg hbnd X hx
  obtain ⟨t,hvt,hp,hbt,hbudget⟩ := raise_v hb hlo hshort
  obtain ⟨T,hT,hS⟩ := Finset.exists_subset_card_eq ((coarse_smaller hb s).trans hx)
  let S : State G := ⟨T,X.property.mono (fun _ h => hT h)⟩
  have hsize : S.val.card = coarseSize n d s := hS
  have hw := coarse_band hbudget hs (Or.inr ⟨rfl,ht⟩) hbt hhi (herr t hp).1 G hc S hsize
  have hz : 1 ≤ exp b := one_le_exp_iff.mpr (by linarith [hb.hv,ht.1])
  have hzu := (exp_le_exp.mpr hhi).trans (exp_log (by norm_num : (0:ℝ)<1.05)).le
  have hm : (S.val.card:ℝ) ≤ 2*L d*N n d := hsize ▸ coarse_upper hb hs
  have hsmall := small_basin G S hbudget (Fintype.card_fin n) hz hzu
    (hbnd.1.trans (partition_mono G hz)) hm
  have hr : ((X.val.card-S.val.card:ℕ):ℝ) ≤ N n d*height d t/320 := by
    rw [hsize]
    linarith [ha X,mul_le_mul_of_nonneg_left (herr t hp).2 hb.hn.le]
  refine start_carry G X (exp_pos b) hb hvt ?_
  rw [Small.dist_bridge,mul_assoc (-(1/320:ℝ)),mul_assoc (1/320:ℝ)]
  exact band_start G S hbudget hz X hT hr hsmall hw
end
end Transition.Relaxed
