import Transition.RelaxedBand
namespace Transition.Relaxed
open P8Hardcore Real
noncomputable section
open Classical
variable {n d : ℕ} {C v z : ℝ} {V : Type} [Fintype V] (G : SimpleGraph V) (S : State G)

theorem budget_log (hb : Budget n d C v) :
    Real.log 3 ≤ N n d * height d v / 320 :=
  le_trans (Real.log_le_log (by norm_num : (0:ℝ)<3)
    (by linarith [Nat.cast_nonneg (α:=ℝ) n] : (3:ℝ) ≤ 4*((n:ℝ)+1))) hb.hsize

theorem height_small (hb : Budget n d C v) : height d v ≤ L d := by
  have hl : 1 ≤ L d := by linarith [hb.hl]
  have hp : 0 < L d := by linarith
  have h1 := stripRadius_upper hp hb.hv hb.hu
  have h2 := div_le_self (by norm_num : (0:ℝ) ≤ 0.02) hl
  linarith [height_radius hp hb.hv hb.hu]

theorem tiny (hb : Budget n d C v) :
    exp (-2*(1/320)*(N n d*height d v)) ≤ 1/2 := by
  rw [← Real.le_log_iff_exp_le (by norm_num : (0:ℝ)<1/2),
    Real.log_div (by norm_num) (by norm_num),Real.log_one]
  linarith [budget_log hb,Real.log_le_log (by norm_num : (0:ℝ)<2) (by norm_num : (2:ℝ)≤3),
    Real.log_nonneg (by norm_num : (1:ℝ)≤3)]

theorem small_basin (hb : Budget n d C v) (hn : Fintype.card V = n)
    (hz : 1 ≤ z) (hzu : z ≤ 1.05)
    (hZ : exp (10*(N n d*L d)) ≤ partition G (fun _ => z))
    (hm : (S.val.card:ℝ) ≤ 2*L d*N n d) (j : ℕ) (hj : (j:ℝ) ≤ 5*N n d/L d) :
    ExitPath.mass (hardCore G (fun _ => z)) (basin G S j) ≤
      exp (-2*(1/320)*(N n d*height d v)) := by
  have hl : 1 ≤ L d := by linarith [hb.hl]
  have hz' : 0 < z := by linarith
  have h1 := basin_upper G S j hz'
  rw [hn] at h1
  refine le_trans h1 ?_
  rw [div_le_iff₀ ((exp_pos _).trans_le hZ)]
  obtain ⟨hjn,hj'⟩ := upper_j hb hj
  refine le_trans (basin_scale hb.hd hl hz'.le hjn
    (hj'.trans (le_mul_of_one_le_left hb.hn.le hz)) hm) ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hZ (exp_pos _).le)
  rw [← exp_add,exp_le_exp]
  have hp := mul_pos hb.hn (by linarith : 0 < L d)
  linarith [mul_le_mul_of_nonneg_left (height_small hb) hb.hn.le,
    mul_le_mul_of_nonneg_right hzu hp.le]

theorem extra_charge {H a b : ℝ} {r : ℕ} (ha : 0 < a)
    (hr : (r:ℝ) ≤ H/320) (hb : b ≤ exp (-(H/80))*a) :
    b / (a / 2^r) ≤ exp (-((1/320:ℝ)+2*(1/320))*H) := by
  have h2 : (2:ℝ)^r ≤ exp (H/320) := by
    rw [← Real.log_le_log_iff (by positivity) (by positivity),Real.log_exp,Real.log_pow]
    exact le_trans (mul_le_of_le_one_right (Nat.cast_nonneg _)
      (by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)])) hr
  rw [div_div_eq_mul_div,div_le_iff₀ ha]
  refine le_trans (mul_le_mul hb h2 (by positivity) (by positivity)) ?_
  rw [mul_right_comm,← exp_add]
  exact le_of_eq (by ring_nf)

theorem band_start [Nonempty V] (hb : Budget n d C v) (hz : 1 ≤ z) (X : State G)
    (hs : S.val ⊆ X.val)
    (hr : ((X.val.card-S.val.card:ℕ):ℝ) ≤ N n d * height d v / 320)
    (hsmall : ∀ j : ℕ, (j:ℝ) ≤ 5*N n d/L d →
      ExitPath.mass (hardCore G (fun _ => z)) (basin G S j) ≤
        exp (-2*(1/320)*(N n d*height d v)))
    (hw : Band n d v (fun j => W G S false j z)) :
    1 - exp (-(1/320)*(N n d*height d v)) ≤
    totalVariation ((evolve (heatBath G z))^[⌈(exp ((1/320)*(N n d*height d v)))⌉₊]
      (pointMass X)) (hardCore G (fun _ => z)) := by
  obtain ⟨i,j,hij,hj,hwidth,hi,h⟩ := hw
  rw [← Finset.card_sdiff hs] at hr
  have hl : 0 < L d := by linarith [hb.hl]
  have width := mul_le_mul_of_nonneg_left (height_radius hl hb.hv hb.hu) hb.hn.le
  have hp : 0 ≤ N n d*height d v := mul_nonneg hb.hn.le (by have := hb.hv; unfold height; positivity)
  have hex : i+(X.val \ S.val).card ≤ j := by
    apply Nat.cast_le (α:=ℝ) |>.mp
    rw [Nat.cast_add]
    linarith
  have h1 := extra_charge hi hr (h j le_rfl (Or.inl rfl))
  have h2 := scale_tail (div_nonneg (W_nonneg G S false j (by linarith : 0 ≤ z))
    (div_nonneg hi.le (by positivity))) (by linarith : 0 ≤ (1/320:ℝ)*(N n d*height d v))
    (by linarith [budget_log hb] : Real.log 3 ≤ (1/320:ℝ)*(N n d*height d v)) h1
  obtain ⟨hμ,hk,_⟩ := thermal G (by linarith : 0 < z)
  let t := ⌈exp ((1/320)*(N n d*height d v))⌉₊
  have he := inner_exit G S X hz hs i j t hex hi
  rw [mul_div_assoc] at he
  refine le_trans ?_ (ExitPath.tv_lower hk hμ (basin G S j) t X)
  change ExitPath.leave _ (basin G S j) t X ≤ _ at he
  unfold t at he ⊢
  linarith [hsmall j hj]
end
end Transition.Relaxed
