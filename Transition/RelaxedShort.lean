import Transition.RelaxedStart
namespace Transition.Relaxed
open Real P8Hardcore Filter
noncomputable section
open Classical
variable {d n : ℕ} {s β b C v : ℝ} (G : Graph n)

def graphBounds (d : ℕ) (s : ℝ) :=
  exp (10*(N n d*L d)) ≤ partition G (fun _ => 1) ∧
  ∀ X : State G, ((X.val.card-anchorSize n d s false:ℕ):ℝ) ≤ 2*N n d*zeta d/L d

theorem partition_mono {z : ℝ} (hz : 1 ≤ z) :
    partition G (fun _ => 1) ≤ partition G (fun _ => z) := by
  unfold partition
  refine Finset.sum_le_sum fun Y _ => ?_
  simp only [weight,Finset.prod_const,one_pow]
  exact one_le_pow₀ hz

theorem anchor_upper (hb : Budget n d C v) (hs : Scale d s) (σ : Bool) :
    (anchorSize n d s σ:ℝ) ≤ 2*L d*N n d := by
  obtain ⟨s',hs',_,hu⟩ := scale_exists_bounds hb.hd hb.hl
  have he := scale_unique hb.hd hs hs'
  subst s'
  have hl : 0 < L d := by linarith [hb.hl]
  have hd := hb.hd
  have hn := hb.hn
  have h : 0 ≤ (if σ then power d (-(2/3)) else zeta d / L d) := by
    unfold power zeta
    split <;> positivity
  let x := (s - if σ then power d (-(2/3)) else zeta d / L d)*N n d
  change (⌊x⌋₊:ℝ) ≤ _
  by_cases hx : 0 ≤ x
  · exact (Nat.floor_le hx).trans (mul_le_mul_of_nonneg_right
      ((sub_le_self _ h).trans hu) hn.le)
  · rw [Nat.floor_of_nonpos (le_of_not_ge hx),Nat.cast_zero]
    positivity

theorem short_cut (hb : Budget n d C v) (hs : Scale d s) (ht : Turn d s β)
    (hlo : β+v ≤ b) (hhi : b ≤ Real.log 1.05) (hshort : b ≤ β+power d (-0.1))
    (hg : shortLayers G d s true β C) (hbnd : graphBounds G d s) :
    ThinCut (law G (exp b)) (fun X Y =>
      (((X.val \ Y.val).card + (Y.val \ X.val).card : ℕ) : ℝ) ≤
        (1/20) * Real.sqrt (v/L d) * N n d)
      ((1/320) * N n d * height d v) := by
  obtain ⟨S,hS⟩ := hg.1
  have hw := short_band hb hs (Or.inl ⟨rfl,ht⟩) hlo hhi hshort G hg S hS
  have hz : 1 ≤ exp b := one_le_exp_iff.mpr (by linarith [hb.hv,ht.1])
  have hzu := (exp_le_exp.mpr hhi).trans (exp_log (by norm_num : (0:ℝ)<1.05)).le
  have hm : (S.val.card:ℝ) ≤ 2*L d*N n d := hS ▸ anchor_upper hb hs true
  have hsmall := small_basin G S hb (Fintype.card_fin n) hz hzu
    (hbnd.1.trans (partition_mono G hz)) hm
  rw [show (1/20:ℝ) * Real.sqrt (v/L d) * N n d = stripRadius d v * N n d/2 by
    unfold stripRadius; ring,
    show (1/320:ℝ)*N n d*height d v = N n d*height d v/320 by ring]
  exact concrete_cut G _ _ _ (band_thin G S hb (exp_pos b)
    (fun j hj => (hsmall j hj).trans (tiny hb)) hw)

theorem short_start [NeZero n] (hb : Budget n d C v) (hs : Scale d s) (ht : RelaxTurn d s β)
    (hlo : β+v ≤ b) (hhi : b ≤ Real.log 1.05) (hshort : b ≤ β+power d (-0.1))
    (hg : shortLayers G d s false β C) (hbnd : graphBounds G d s)
    (X : State G) (hx : anchorSize n d s false ≤ X.val.card) :
    1 - exp (-(1/320) * N n d * height d v) ≤
      distAt G (exp b) ⌈exp ((1/320) * N n d * height d v)⌉₊ X := by
  obtain ⟨T,hT,hc⟩ := Finset.exists_subset_card_eq hx
  let S : State G := ⟨T,X.property.mono (fun _ h => hT h)⟩
  have hS : S.val.card = anchorSize n d s false := hc
  have hw := short_band hb hs (Or.inr ⟨rfl,ht⟩) hlo hhi hshort G hg S hS
  have hz : 1 ≤ exp b := one_le_exp_iff.mpr (by linarith [hb.hv,ht.1])
  have hzu := (exp_le_exp.mpr hhi).trans (exp_log (by norm_num : (0:ℝ)<1.05)).le
  have hm : (S.val.card:ℝ) ≤ 2*L d*N n d := hS ▸ anchor_upper hb hs false
  have hsmall := small_basin G S hb (Fintype.card_fin n) hz hzu
    (hbnd.1.trans (partition_mono G hz)) hm
  have hr : ((X.val.card-S.val.card:ℕ):ℝ) ≤ N n d*height d v/320 := by
    rw [hS]
    exact (hbnd.2 X).trans hb.hextra
  rw [Small.dist_bridge,mul_assoc (-(1/320:ℝ)),mul_assoc (1/320:ℝ)]
  exact band_start G S hb hz X hT hr hsmall hw
end
end Transition.Relaxed
