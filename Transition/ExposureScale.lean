import Transition.LayerBadWeight
import Transition.RelaxedFirstMoment

namespace Transition
noncomputable section
open Classical Filter Real

theorem insertion_degree_budget : ∀ᶠ d : ℕ in atTop, 1000 ≤ d ∧ 1 ≤ L d ∧
    3*L d/d ≤ 0.0007 ∧ 1000*(L d)^2/d ≤ power d (-0.75) := by
  have h := (isLittleO_log_rpow_rpow_atTop 2 (show (0:ℝ)<0.25 by norm_num)).def
    (show (0:ℝ)<0.001 by norm_num)
  have hl := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [eventually_ge_atTop (1000:ℕ),hl.eventually (eventually_ge_atTop (1:ℝ)),
    tendsto_natCast_atTop_atTop.eventually h,
    (neg_power_limit (a:=0.75) (by norm_num)).eventually
      (eventually_le_nhds (show (0:ℝ)<0.2 by norm_num))] with d hd hL ht hp
  have hd₀ : (0:ℝ) < d := Nat.cast_pos.mpr (by omega)
  change 1 ≤ L d at hL
  have hL₀ : 0 ≤ L d := by linarith only [hL]
  change Norm.norm ((L d)^(2:ℝ)) ≤ 0.001 * Norm.norm ((d:ℝ)^(0.25:ℝ)) at ht
  rw [show (2:ℝ) = (2:ℕ) by norm_num,Real.rpow_natCast,
    Real.norm_of_nonneg (sq_nonneg _),Real.norm_of_nonneg (Real.rpow_nonneg hd₀.le _)] at ht
  have hpow : (d:ℝ)^(0.25:ℝ)/d = power d (-0.75) := by
    unfold power
    calc
      _ = (d:ℝ)^(0.25:ℝ)/(d:ℝ)^(1:ℝ) := by rw [rpow_one]
      _ = _ := by rw [← Real.rpow_sub hd₀]; norm_num
  have ht' : 1000*(L d)^2/d ≤ power d (-0.75) := by
    rw [← hpow]
    exact div_le_div_of_nonneg_right (by linarith only [ht]) hd₀.le
  have hsq : L d ≤ (L d)^2 := by
    nlinarith only [mul_le_mul_of_nonneg_right hL hL₀]
  have hthree : 3*L d/d ≤ 3*(L d)^2/d :=
    div_le_div_of_nonneg_right (by linarith only [hsq]) hd₀.le
  change power d (-0.75) ≤ 0.2 at hp
  refine ⟨hd,hL,?_,ht'⟩
  calc
    _ ≤ _ := hthree
    _ = (3/1000)*(1000*(L d)^2/d) := by ring
    _ ≤ (3/1000)*power d (-0.75) := mul_le_mul_of_nonneg_left ht' (by norm_num)
    _ ≤ _ := by linarith only [hp]

theorem poolMarkRate_ge {n d : ℕ} (S B : Finset (Fin n)) (σ : Bool) (p : Pairing n d)
    (hSB : Disjoint S B) (hn : 0 < n) (hd : 0 < d) (hm : S.card + 2*B.card < n) :
    (remaining S B p).card/N n d ≤ (d:ℝ)*poolMarkRate S B σ p := by
  let M := Fintype.card (remainingPool S B σ p)
  have h₀ : 0 < M :=
    (Nat.mul_pos (by omega : 0 < n-S.card-2*B.card) hd).trans_le
      (remainingPool_card_bounds S B σ p hSB).1
  have hM : (M:ℝ) ≤ (n:ℝ)*d := by
    exact_mod_cast (remainingPool_card_bounds S B σ p hSB).2
  have hMn : 0 < (M:ℝ) := Nat.cast_pos.mpr h₀
  have hn' : (0:ℝ) < n := Nat.cast_pos.mpr hn
  have hd' : (0:ℝ) < d := Nat.cast_pos.mpr hd
  calc
    _ = (d:ℝ)*((d:ℝ)*(remaining S B p).card/(n*d)) := by unfold N; field_simp; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_left (by positivity) hMn hM) hd'.le

set_option maxHeartbeats 1200000 in
theorem pool_insert_budget {n d : ℕ} (S B : Finset (Fin n)) (σ : Bool) (p : Pairing n d)
    (hSB : Disjoint S B) (hn : 0 < n) (hd : 0 < d)
    (hL : 1 ≤ L d) (hdL : 3*L d/d ≤ 0.0007)
    (hS : (S.card:ℝ) ≤ 2*L d*N n d) (hB : (B.card:ℝ) ≤ 0.09*N n d) :
    let w := poolMarkRate S B σ p
    let x := (remaining S B p).card / N n d
    x ≤ (d:ℝ)*w ∧ w ≤ 0.001 ∧ (d:ℝ)*w ≤ 2.01*L d ∧
      (d:ℝ)*w-x+2*d*w^2 ≤ 44*(L d)^2/d := by
  let q := ((S.card:ℝ)+2*B.card)/n
  let x := (remaining S B p).card / N n d
  let w := poolMarkRate S B σ p
  have hd' : (0:ℝ) < d := Nat.cast_pos.mpr hd
  have hn' : (0:ℝ) < n := Nat.cast_pos.mpr hn
  have hN : 0 < N n d := by unfold N; positivity
  have hq : 0 ≤ q := by dsimp [q]; positivity
  have hq₁ : q ≤ 3*L d/d := by
    dsimp only [q]
    apply (div_le_iff₀ hn').mpr
    have h := mul_le_mul_of_nonneg_right (show 2*L d+0.18 ≤ 3*L d by linarith) hN.le
    calc
      _ ≤ (2*L d+0.18)*N n d := by linarith only [hS,hB]
      _ ≤ _ := h.trans_eq (by unfold N; ring)
  have hq₂ := hq₁.trans hdL
  have hq₀ : 0 < 1-q := by linarith
  have hm : S.card + 2*B.card < n := by
    have h : q < 1 := by linarith
    exact_mod_cast (div_lt_one hn').mp h
  have hx : 0 ≤ x := by dsimp [x]; positivity
  have hw : 0 ≤ w := by dsimp [w,poolMarkRate]; positivity
  have hx' : x ≤ 2*L d := by
    apply (div_le_iff₀ hN).mpr
    exact (Nat.cast_le.mpr (Finset.card_filter_le _ _)).trans hS
  have hwd : (d:ℝ)*w ≤ x/(1-q) := by
    refine (mul_le_mul_of_nonneg_left (poolMarkRate_le S B σ hSB p hd hm) hd'.le).trans_eq ?_
    dsimp only [x,q,N]
    field_simp
    <;> ring
  have hwd' : (d:ℝ)*w ≤ 2.01*L d := by
    refine hwd.trans ((div_le_iff₀ hq₀).mpr (hx'.trans ?_))
    have h := mul_le_mul_of_nonneg_left hq₂ (show 0 ≤ L d by linarith)
    nlinarith only [h,hL]
  have hw' : w ≤ 0.001 := by
    have h := (div_le_iff₀ hd').mp hdL
    exact le_of_mul_le_mul_left (show (d:ℝ)*w ≤ (d:ℝ)*0.001 by
      linarith only [hwd',h]) hd'
  have hδ : (d:ℝ)*w-x ≤ 2*x*q := by
    refine sub_le_iff_le_add.mpr (hwd.trans ((div_le_iff₀ hq₀).mpr ?_))
    have h := mul_le_mul_of_nonneg_left (show 2*q ≤ 1 by linarith) (mul_nonneg hx hq)
    nlinarith only [h]
  have hwx : w ≤ 2*x/d := by
    apply (le_div_iff₀ hd').mpr
    rw [mul_comm]
    have h := mul_le_mul_of_nonneg_left (show 2*q ≤ 1 by linarith) hx
    linarith only [h,hδ]
  have hs₂ : x*q ≤ 6*(L d)^2/d := by
    refine (mul_le_mul hx' hq₁ hq (by positivity)).trans_eq ?_
    ring
  have hw₂ : (d:ℝ)*w^2 ≤ 16*(L d)^2/d := by
    have hh := pow_le_pow_left₀ hw
      (hwx.trans (div_le_div_of_nonneg_right (show 2*x ≤ 4*L d by linarith only [hx']) hd'.le)) 2
    refine (mul_le_mul_of_nonneg_left hh hd'.le).trans_eq ?_
    field_simp
    <;> ring
  change x ≤ (d:ℝ)*w ∧ w ≤ 0.001 ∧ (d:ℝ)*w ≤ 2.01*L d ∧
    (d:ℝ)*w-x+2*d*w^2 ≤ 44*(L d)^2/d
  refine ⟨poolMarkRate_ge S B σ p hSB hn hd hm,hw',hwd',?_⟩
  calc
    _ = ((d:ℝ)*w-x)+2*((d:ℝ)*w^2) := by ring
    _ ≤ 2*(x*q)+2*(16*(L d)^2/d) :=
      add_le_add (by simpa only [mul_assoc] using hδ)
        (mul_le_mul_of_nonneg_left hw₂ (by norm_num))
    _ ≤ 2*(6*(L d)^2/d)+2*(16*(L d)^2/d) :=
      add_le_add_right (mul_le_mul_of_nonneg_left hs₂ (by norm_num)) _
    _ = _ := by ring

theorem coarse_tail_budget : ∀ᶠ d : ℕ in atTop, ∀ᶠ n : ℕ in atTop, ∀ k : ℝ,
    (n:ℝ)/2 ≤ k →
      ((n:ℝ)*d+1) * exp (-k*(power d (-0.302))^2/(2*exp (0.53*L d))) ≤
        exp (-N n d*power d (-0.14)) := by
  have hpow : Tendsto (fun d : ℕ => power d 0.006) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 0.006)).comp
      tendsto_natCast_atTop_atTop
  filter_upwards [eventually_gt_atTop (0:ℕ),hpow.eventually (eventually_ge_atTop (8:ℝ))]
    with d hd he
  change 8 ≤ power d 0.006 at he
  let a := power d (-0.14)/(d:ℝ)
  have hd' : (0:ℝ) < d := Nat.cast_pos.mpr hd
  have ha : 0 < a := by dsimp [a,power]; positivity
  filter_upwards [Relaxed.poly_decay d ha (show (0:ℝ) < 1 by norm_num)] with n hn k hk
  have hbig : 2*a ≤ power d (-1.134)/4 := by
    have hp : 0 < power d (-1.14) := by unfold power; positivity
    have ha' : a = power d (-1.14) := by
      unfold a power
      calc
        (d:ℝ)^(-0.14:ℝ)/d = (d:ℝ)^(-0.14:ℝ)/(d:ℝ)^(1:ℝ) := by rw [Real.rpow_one]
        _ = _ := by rw [← Real.rpow_sub hd']; norm_num
    have hmul : power d (-1.14)*power d 0.006 = power d (-1.134) := by
      unfold power
      rw [← Real.rpow_add hd']
      norm_num
    have h := mul_le_mul_of_nonneg_left he hp.le
    rw [hmul] at h
    rw [ha']
    linarith only [h]
  have hscale : (power d (-0.302))^2/(2*exp (0.53*L d)) =
      power d (-1.134)/2 := by
    have hp := Real.rpow_def_of_pos hd' (0.53:ℝ)
    rw [mul_comm] at hp
    unfold L
    rw [← hp]
    unfold power
    rw [← Real.rpow_mul_natCast (Nat.cast_nonneg d),div_mul_eq_div_div_swap,
      ← Real.rpow_sub hd']
    norm_num
  have hk' : a*n+a*n ≤ k*((power d (-0.302))^2/(2*exp (0.53*L d))) := by
    rw [hscale]
    have hp : 0 ≤ power d (-1.134)/2 := by unfold power; positivity
    have h := mul_le_mul_of_nonneg_right hk hp
    have h' := mul_le_mul_of_nonneg_right hbig (Nat.cast_nonneg (α:=ℝ) n)
    linarith only [h,h']
  have hfac : ((n:ℝ)*d+1)*exp (-a*n) ≤ 1 := by
    refine (mul_le_mul_of_nonneg_right ?_ (exp_pos _).le).trans hn
    simpa only [pow_one] using pow_le_pow_right₀
      (show 1 ≤ (n:ℝ)*d+1 by linarith [show 0 ≤ (n:ℝ)*d by positivity])
      (show 1 ≤ (4:ℕ) by decide)
  calc
    _ ≤ ((n:ℝ)*d+1) * exp (-a*n + -a*n) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply exp_le_exp.mpr
      have h := neg_le_neg hk'
      simp only [neg_mul,neg_div,neg_add_rev] at h ⊢
      simpa only [mul_div_assoc,mul_comm,mul_left_comm,mul_assoc] using h
    _ ≤ _ := by
      rw [exp_add,← mul_assoc]
      have hs : -a*(n:ℝ) = -N n d*power d (-0.14) := by unfold a N; ring
      exact (mul_le_of_le_one_left (exp_pos _).le hfac).trans_eq (congrArg exp hs)

end
end Transition
