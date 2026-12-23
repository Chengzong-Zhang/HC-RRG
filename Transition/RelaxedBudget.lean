import Transition.RelaxedLattice
namespace Transition.Relaxed
noncomputable section
open P8Hardcore Real Filter
open Classical
variable {d n : ℕ} {v C K : ℝ}

theorem width_height (hd : 0 < d) (hl : 0 < L d) :
    height d (width d) = zeta d := by
  have hp : 0 < (d:ℝ) := by positivity
  have hw : 0 < width d := by unfold width power; positivity
  have hz : 0 < zeta d := by unfold zeta; positivity
  have he : 0 < height d (width d) := by unfold height; positivity
  apply (Real.log_injOn_pos (Set.mem_Ioi.mpr he) (Set.mem_Ioi.mpr hz))
  rw [height,Real.log_mul (by positivity) (by positivity),Real.log_rpow hw,Real.log_sqrt hl.le,
    width,power,Real.log_mul (by positivity) (by positivity),Real.log_rpow hp,Real.log_rpow hl,
    zeta,Real.log_rpow (mul_pos hp hl),Real.log_mul hp.ne' hl.ne']
  ring

theorem width_lower (hd : 0 < d) (hl : 0 < L d) (hK : 1 ≤ K)
    (hv : K * width d ≤ v) :
    K * zeta d ≤ height d v := by
  have hw : 0 < width d := by unfold width power; positivity
  have hk : 0 < K := by linarith
  rw [← width_height hd hl,height,height]
  have he : K ≤ K ^ (1.5:ℝ) := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hK
      (show (1:ℝ) ≤ 1.5 by norm_num)
  have h := Real.rpow_le_rpow (mul_pos hk hw).le hv (show (0:ℝ) ≤ 1.5 by norm_num)
  rw [Real.mul_rpow hk.le hw.le] at h
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_right he (by positivity)).trans h)
    (sqrt_nonneg _)

theorem height_radius (hl : 0 < L d) (hv : 0 < v) (hu : v ≤ 0.01 / L d) :
    height d v ≤ stripRadius d v := by
  have he := congrArg (L d*v*·) (stripRadius_zoom hl hv)
  have hh := mul_le_mul_of_nonneg_right ((le_div_iff₀ hl).mp hu)
    (by unfold stripRadius; positivity : 0 ≤ stripRadius d v)
  have hp : 0 < stripRadius d v := by unfold stripRadius; positivity
  linarith only [he,hh,hp,zoom_height hl hv]

structure Budget (n d : ℕ) (C v : ℝ) : Prop where
  hd : 0 < d
  hl : 100000000 ≤ L d
  hn : 0 < N n d
  hv : 0 < v
  hu : v ≤ 0.01/L d
  herr : C*zeta d ≤ height d v / 160
  hextra : 2*N n d*zeta d / L d ≤ N n d * height d v / 320
  hsize : Real.log (4*((n:ℝ)+1)) ≤ N n d * height d v / 320
  hwidth : 2 ≤ stripRadius d v * N n d

theorem budget (hd : 0 < d) (hl : 100000000 ≤ L d) (hn : 0 < N n d)
    (hc : 0 < C) (hv : (1000*(C+1))*width d ≤ v) (hu : v ≤ 0.01 / L d)
    (hsize : Real.log (4*((n:ℝ)+1)) ≤ N n d * zeta d)
    (hbig : 2 ≤ N n d * zeta d) : Budget n d C v := by
  have hp : 0 < L d := by linarith
  have hv' : 0 < v := lt_of_lt_of_le (by unfold width power; positivity) hv
  have h0 := width_lower hd hp (by linarith : (1:ℝ) ≤ 1000*(C+1)) hv
  have hz : 0 < zeta d := by unfold zeta; positivity
  have h1 : 1000 * zeta d ≤ height d v := by linarith [mul_pos hc hz]
  have h2 := mul_le_mul_of_nonneg_left h1 hn.le
  have h3 : 0 < N n d * zeta d := by positivity
  refine ⟨hd,hl,hn,hv',hu,by linarith,?_,by linarith,?_⟩
  · exact le_trans (div_le_self (by positivity) (by linarith)) (by linarith)
  · linarith [mul_le_mul_of_nonneg_left (height_radius hp hv' hu) hn.le]

theorem budget_size (hd : 0 < d) (hl : 0 < L d) :
    ∀ᶠ n : ℕ in atTop, Real.log (4*((n:ℝ)+1)) ≤ N n d*zeta d ∧ 2 ≤ N n d*zeta d := by
  have hz : 0 < zeta d := by unfold zeta; positivity
  have hp : 0 < (d:ℝ) := by positivity
  have h : Tendsto (fun n : ℕ => Real.log (n:ℝ)/(n:ℝ)) atTop (nhds 0) :=
    Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp tendsto_natCast_atTop_atTop
  have hi : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hb : 0 < zeta d / (2*d) := by positivity
  filter_upwards [hi.eventually (eventually_ge_atTop 1),h.eventually (gt_mem_nhds hb),
    hi.eventually (eventually_ge_atTop (8/(zeta d/(2*d))))] with n hn ht hu
  have hn' : 0 < (n:ℝ) := by linarith
  have h1 := (div_lt_iff₀ hn').mp ht
  have h2 := (div_le_iff₀ hb).mp hu
  have he : N n d * zeta d = 2*((zeta d/(2*d))*n) := by
    unfold N
    field_simp
    ring
  constructor
  · have hh := Real.log_le_log (by positivity : 0 < 4*((n:ℝ)+1))
      (by linarith : 4*((n:ℝ)+1) ≤ 8*n)
    rw [Real.log_mul (by norm_num) hn'.ne'] at hh
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<8)]
  · linarith
end
end Transition.Relaxed
