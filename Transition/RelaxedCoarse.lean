import Transition.RelaxedShort
namespace Transition.Relaxed
open Real P8Hardcore Filter
noncomputable section
open Classical
variable {d n : ℕ} {s β b C D v t : ℝ} {σ : Bool}

def coarseSize (n d : ℕ) (s : ℝ) := ⌊(s-power d (-0.33))*N n d⌋₊

def coarseLayers (G : Graph n) (d : ℕ) (s D : ℝ) :=
  ∀ (σ : Bool) (S : State G), S.val.card = coarseSize n d s →
    ∀ b : ℝ, 0 ≤ b → b ≤ Real.log 1.05 →
    ∀ j : ℕ, (j:ℝ) ≤ 0.09*N n d →
      0 < W G S σ j (exp b) ∧
      |Real.log (W G S σ j (exp b)) / N n d -
        layerProfile d s (if σ then 1 else 0) (j / N n d) b| ≤ D * power d (-0.302)

def Profile41 : Prop := ∃ D : ℝ, 0 < D ∧ ∀ᶠ d : ℕ in atTop,
  WithHighProbabilityDegree d fun _ G => ∀ s, Scale d s → coarseLayers G d s D

theorem coarse_smaller (hb : Budget n d C v) (s : ℝ) :
    coarseSize n d s ≤ anchorSize n d s false := by
  have hl : 1 ≤ L d := by linarith [hb.hl]
  have hd : (1:ℝ) ≤ d := by exact_mod_cast hb.hd
  have hz : zeta d ≤ power d (-0.33) := by
    unfold zeta power
    exact le_trans (Real.rpow_le_rpow_of_nonpos (by linarith : (0:ℝ)<d)
      (le_mul_of_one_le_right (Nat.cast_nonneg _) hl) (by norm_num : (-0.5:ℝ) ≤ 0))
      (Real.rpow_le_rpow_of_exponent_le hd (by norm_num))
  have h1 := (div_le_self (show 0 ≤ zeta d by unfold zeta; positivity) hl).trans hz
  simp only [coarseSize,anchorSize,Bool.false_eq_true,if_false]
  exact Nat.floor_mono (mul_le_mul_of_nonneg_right (sub_le_sub_left h1 s) hb.hn.le)

theorem coarse_ceiling (hd : 0 < d) (hl : 100000000 ≤ L d) :
    power d (-0.2) ≤ 0.01/L d := by
  have hp : 0 < L d := by linarith
  have hd' : 0 < (d:ℝ) := by positivity
  rw [le_div_iff₀ hp,← Real.log_le_log_iff (by unfold power; positivity) (by norm_num),
    Real.log_mul (by unfold power; positivity) hp.ne',power,Real.log_rpow hd',
    show (0.01:ℝ) = 100⁻¹ by norm_num,Real.log_inv,show Real.log d = L d from rfl]
  linarith [log_large hl,Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<100)]

theorem coarse_errors (hD : 0 < D) :
    ∀ᶠ d : ℕ in atTop, ∀ t : ℝ, power d (-0.2) ≤ t →
      D * power d (-0.302) ≤ height d t / 160 ∧
      2 * power d (-0.33) ≤ height d t / 320 := by
  filter_upwards [eventually_gt_atTop (1:ℕ),large_degree,
    (neg_power_limit (by norm_num : (0:ℝ)<0.002)).eventually
      (gt_mem_nhds (by positivity : (0:ℝ)<1/(160*D))),
    (neg_power_limit (by norm_num : (0:ℝ)<0.03)).eventually
      (gt_mem_nhds (by norm_num : (0:ℝ)<1/640))] with d hd hl he hf t ht
  have hp := log_pos_degree hd
  have hr : 1 ≤ Real.sqrt (L d) := by nlinarith [Real.sq_sqrt hp.le,hl.2,Real.sqrt_nonneg (L d)]
  have hh : 0 < height d t := by
    have ht' : 0 < t := lt_of_lt_of_le (by unfold power; positivity) ht
    unfold height
    positivity
  have h1 := scale_error (e:=-0.302) hd ht
  have h2 := scale_error (e:=-0.33) hd ht
  rw [show (-0.302:ℝ) - -0.2*1.5 = -0.002 by norm_num] at h1
  rw [show (-0.33:ℝ) - -0.2*1.5 = -0.03 by norm_num] at h2
  have h3 := lt_of_le_of_lt (h1.trans (div_le_self (by unfold power; positivity) hr)) he
  have h4 := lt_of_le_of_lt (h2.trans (div_le_self (by unfold power; positivity) hr)) hf
  rw [div_lt_div_iff₀ hh (by positivity)] at h3 h4
  constructor <;> linarith

theorem height_mono (hv : 0 < v) (ht : v ≤ t) (d : ℕ) : height d v ≤ height d t :=
  mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hv.le ht (by norm_num)) (sqrt_nonneg _)

theorem radius_mono (hl : 0 < L d) (ht : v ≤ t) : stripRadius d v ≤ stripRadius d t :=
  div_le_div_of_nonneg_right (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right ht hl.le))
    (by norm_num)

theorem raise_budget (hb : Budget n d C v) (ht : v ≤ t) (hu : t ≤ 0.01/L d) :
    Budget n d C t := by
  have hl : 0 < L d := by linarith [hb.hl]
  have hh := height_mono hb.hv ht d
  have h1 := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hh hb.hn.le)
    (by norm_num : (0:ℝ) ≤ 320)
  exact ⟨hb.hd,hb.hl,hb.hn,hb.hv.trans_le ht,hu,
    hb.herr.trans (div_le_div_of_nonneg_right hh (by norm_num)),hb.hextra.trans h1,hb.hsize.trans h1,
    hb.hwidth.trans (mul_le_mul_of_nonneg_right (radius_mono hl ht) hb.hn.le)⟩

theorem coarse_band (hb : Budget n d C t) (hs : Scale d s)
    (ht : (σ = true ∧ Turn d s β) ∨ (σ = false ∧ RelaxTurn d s β))
    (hlo : β+t ≤ b) (hhi : b ≤ Real.log 1.05) (herr : D * power d (-0.302) ≤ height d t/160)
    (G : Graph n) (hg : coarseLayers G d s D)
    (S : State G) (hS : S.val.card = coarseSize n d s) :
    Band n d t (fun j => W G S σ j (exp b)) := by
  have hp : 0 < β := ht.elim (fun h => h.2.1) (fun h => h.2.1)
  have hl : 0 < L d := by linarith [hb.hl]
  refine profile_band hb hs ht hlo hhi _ herr (fun j hj => hg σ S hS b
    (by linarith [hb.hv]) hhi j (hj.trans ?_))
  rw [div_le_iff₀ hl,mul_right_comm (0.09:ℝ)]
  exact mul_le_mul_of_nonneg_right (by linarith [hb.hl]) hb.hn.le
end
end Transition.Relaxed
