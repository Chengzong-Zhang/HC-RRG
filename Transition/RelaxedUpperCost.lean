import Transition.RelaxedFineMesh
namespace Transition.Relaxed
open Real Filter Finset P8Hardcore
noncomputable section
open Classical
variable {n d m : ℕ} {s δ : ℝ}

theorem anchor_rate (hd : 0 < d) (hL : 100000000 ≤ L d) (hs : Scale d s)
    (hp : 0 < N n d) (hδ : 0 ≤ δ) (hne : 1 ≤ N n d*δ)
    (hm : m = ⌊(s-δ)*N n d⌋₊) :
    (s-(m:ℝ)/N n d)*(1+(m:ℝ)/(2*N n d)) ≤ 2*δ*(1+L d) := by
  obtain ⟨t,ht,_,hu⟩ := scale_exists_bounds hd hL
  rw [← scale_unique hd hs ht] at hu
  have hlo : s-(m:ℝ)/N n d ≤ 2*δ := by
    rw [sub_le_comm,le_div_iff₀ hp,hm]
    linarith [Nat.lt_floor_add_one ((s-δ)*N n d)]
  have hhi : (m:ℝ)/(2*N n d) ≤ L d := by
    rw [div_le_iff₀ (by positivity),hm]
    have hm' : (s-δ)*N n d ≤ 2*L d*N n d :=
      mul_le_mul_of_nonneg_right ((sub_le_self _ hδ).trans hu) hp.le
    have hl : 0 < L d := by linarith
    exact ((Nat.cast_le.mpr (Nat.floor_mono hm')).trans
      (Nat.floor_le (by positivity))).trans_eq (by ring)
  exact mul_le_mul hlo (add_le_add_left hhi 1) (by positivity) (by positivity)

theorem coarse_rate :
    ∀ᶠ d : ℕ in atTop, 2*power d (-0.33)*(1+L d) ≤ power d (-0.302) := by
  filter_upwards [large_degree,(log_times_power (a:=0.028) (by norm_num)).eventually
    (gt_mem_nhds (by norm_num : (0:ℝ)<1/4))]
    with d hd h
  have hd' : 0 < (d:ℝ) := Nat.cast_pos.mpr hd.1
  have h1 : 1 ≤ L d := by linarith [hd.2]
  have he : power d (-0.028)*power d (-0.302) = power d (-0.33) := by
    unfold power
    rw [← Real.rpow_add hd']
    norm_num
  have h2 := mul_le_mul_of_nonneg_right h.le (by unfold power; positivity : 0 ≤ power d (-0.302))
  rw [mul_assoc,he] at h2
  linarith [mul_le_mul_of_nonneg_right h1 (by unfold power; positivity : 0 ≤ power d (-0.33))]

theorem fine_rate (hd : 0 < d) (hL : 100000000 ≤ L d) (σ : Bool) :
    2*(if σ then power d (-(2/3)) else zeta d/L d)*(1+L d) ≤ 4*zeta d := by
  have hp : 0 < L d := by linarith
  have h1 : (if σ then power d (-(2/3)) else zeta d/L d) ≤ zeta d/L d := by
    split
    · exact fine_order hd hL
    · exact le_rfl
  have hu : zeta d/L d ≤ zeta d :=
    div_le_self (by unfold zeta; positivity) (by linarith)
  linarith [mul_le_mul_of_nonneg_right h1 hp.le, div_mul_cancel₀ (zeta d) hp.ne']
end
end Transition.Relaxed
