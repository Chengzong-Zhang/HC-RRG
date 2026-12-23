import Transition.SmallActivity
import Transition.SmallActivityGrowth

namespace Transition.Small
open P8Hardcore Finset Real Filter
open scoped Topology
noncomputable section
open Classical
set_option maxHeartbeats 750000
attribute [local instance high] stateFintype
variable {n d : ℕ} {z a : ℝ}

theorem growth_scale (C a : ℝ) :
    ∀ᶠ n : ℕ in atTop,
    4 * C^2 * (n * Real.log n / 32 * (n:ℝ)^(1/50:ℝ) + n / (2*a)) <
      ((n:ℝ)^(-(1/16):ℝ) * (n * (n:ℝ)^(-(1/8):ℝ)))^2 := by
  have ha := log_times_power (a:=5/8 - 1/50) (by norm_num)
  have hb := neg_power_limit (a:=5/8) (by norm_num)
  have h : Tendsto (fun n : ℕ => 4 * C^2 * (L n * power n (-(5/8 - 1/50)) / 32 +
      power n (-(5/8))/(2*a))) atTop (𝓝 0) := by
    simpa using ((ha.div_const 32).add (hb.div_const (2*a))).const_mul (4*C^2)
  filter_upwards [eventually_ge_atTop 1, h.eventually (gt_mem_nhds zero_lt_one)]
    with n hn ht
  have hn0 : (0:ℝ) < n := Nat.cast_pos.mpr hn
  have he : (((n:ℝ)^(-(1/16):ℝ) * (n * (n:ℝ)^(-(1/8):ℝ)))^2) *
      ((n:ℝ)^(-(5/8):ℝ)) = n := by
    rw [show ((n:ℝ) * (n:ℝ)^(-(1/8):ℝ)) = (n:ℝ)^(1+ -(1/8):ℝ) by
      rw [Real.rpow_add hn0,Real.rpow_one],← Real.rpow_add hn0,
      ← Real.rpow_mul_natCast hn0.le, ← Real.rpow_add hn0]
    norm_num
  apply lt_of_mul_lt_mul_right _ (Real.rpow_nonneg hn0.le (-(5/8):ℝ))
  rw [he]
  unfold L power at ht
  rw [show -(5/8 - 1/50:ℝ) = (1/50) + -(5/8) by ring,Real.rpow_add hn0] at ht
  convert mul_lt_mul_of_pos_right ht hn0 using 1 <;> ring

theorem short_time {t : ℕ} (hd : 0 < d) (ht : (t:ℝ) ≤ n * Real.log n / (100*d)) :
    (t:ℝ) ≤ n * Real.log n / 32 := by
  have hd1 : (1:ℝ) ≤ d := by exact_mod_cast hd
  have h := (le_div_iff₀ (by positivity : (0:ℝ) < 100*d)).mp ht
  nlinarith [(Nat.cast_nonneg t : (0:ℝ) ≤ t)]

theorem general_medium (G : Graph n) [Nonempty (Fin n)] (hn : 2 ≤ n) (hd0 : 0 < d)
    (hd : ∀ i, degreeInto G univ i ≤ d) (hz : 0 < z) (hz2 : z ≤ 2)
    (ha : 0 < a) (hg : a/n ≤ gap G z) (hmed : (n:ℝ)^(-(1/8):ℝ) ≤ z)
    (hscale : 4 * (9 * (d+1:ℝ))^2 * (n * Real.log n / 32 * (n:ℝ)^(1/50:ℝ) + n / (2*a)) <
      ((n:ℝ)^(-(1/16):ℝ) * (n * (n:ℝ)^(-(1/8):ℝ)))^2)
    {ε : ℝ} (he : ε ≤ 1/2) {t : ℕ} (hit : Hit (law G z) (heatBath G z) ε t) :
    n * Real.log n / (100*d) < (t:ℝ) := by
  by_contra! htime
  have ht := short_time hd0 htime
  obtain ⟨X,hX⟩ := overlap_exists G hz t
  let F := overlap G z X
  let q := (evolve (heatBath G z))^[t] (pointMass X)
  let μ := law G z
  let C := 9 * (d+1:ℝ)
  have hC : 0 < C := by unfold C; positivity
  have hn0 : (0:ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hsrv := survival_at_log hn ht
  have hF := overlap_lip G hz X
  rw [gap_bridge] at hg
  have hv : variance μ F ≤ n/(2*a) := by
    have h := stationary_var G hz hF _ hg
    rw [div_mul_eq_mul_div,div_le_iff₀ hn0] at h
    apply (le_div_iff₀ (by positivity : (0:ℝ) < 2*a)).mpr
    linarith only [h]
  have htimevar : variance q F ≤ n * Real.log n / 32 * (n:ℝ)^(1/50:ℝ) := by
    have h := variance_exp G hz hd hF t X
    rw [Fintype.card_fin] at h
    refine h.trans (mul_le_mul ht ?_ (exp_pos _).le ((Nat.cast_nonneg _).trans ht))
    rw [Real.rpow_def_of_pos hn0,Real.exp_le_exp]
    apply (div_le_iff₀ hn0).mpr
    have h' := (le_div_iff₀ (by positivity : (0:ℝ) < 100*d)).mp htime
    linarith only [h']
  obtain ⟨hp,hk,_,_⟩ := thermal G hz
  have hclose : (mean q F - mean μ F)^2 ≤ 4 * (n * Real.log n/32 * (n:ℝ)^(1/50:ℝ) + n/(2*a)) :=
    (mean_close hp (time_prob hk t X) ((hit X).trans he) F).trans
      (mul_le_mul_of_nonneg_left (add_le_add htimevar hv) (by norm_num))
  have hlow : (n:ℝ)^(-(1/16):ℝ) * (n * (n:ℝ)^(-(1/8):ℝ)) ≤ C*(mean q F - mean μ F) := by
    calc
      _ ≤ survival n ^ t * (n*z) :=
        mul_le_mul hsrv (mul_le_mul_of_nonneg_left hmed hn0.le) (by positivity)
          ((by positivity : 0 ≤ (n:ℝ)^(-(1/16):ℝ)).trans hsrv)
      _ ≤ survival n ^ t * (C * ∑ i, variance μ (bit G i)) :=
        mul_le_mul_of_nonneg_left (bit_variance_sum G hz hz2 hd)
          ((by positivity : 0 ≤ (n:ℝ)^(-(1/16):ℝ)).trans hsrv)
      _ ≤ _ := by rw [mul_left_comm]; exact mul_le_mul_of_nonneg_left hX hC.le
  apply hscale.not_le
  refine (pow_le_pow_left₀ (by positivity) hlow 2).trans ?_
  rw [mul_pow]
  exact (mul_le_mul_of_nonneg_left hclose (sq_nonneg C)).trans_eq (by unfold C; ring)

/-- The time lower bound throughout the bounded fast window follows from
the discrete gap lower bound with no activity floor. -/
theorem lower_of_gap (d : ℕ) (hd0 : 0 < d) (a : ℝ) (ha : 0 < a) :
    ∀ᶠ n : ℕ in atTop, ∀ G : Graph n, (∀ i, degreeInto G Finset.univ i ≤ d) →
      ∀ z : ℝ, 0 < z → z ≤ 2 → a/n ≤ gap G z →
      ∀ ε : ℝ, 0 < ε → ε ≤ 1/2 → ∀ t, Hit (law G z) (heatBath G z) ε t →
      1/(200*d+2:ℝ) * n * Real.log (n/ε) ≤ (t:ℝ) := by
  filter_upwards [eventually_ge_atTop 2,tiny_lower d,growth_scale (9 * (d+1:ℝ)) a]
    with n hn htiny hscale
  letI : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  intro G hd z hz hz2 hg ε he he' t hit
  have hl : n * Real.log n / (100*d) < (t:ℝ) := by
    rcases le_total z ((n:ℝ)^(-(1/8):ℝ)) with h|h
    · exact lt_of_not_ge fun ht => (htiny G hd z hz h ε he' t hit).not_le (short_time hd0 ht)
    · exact general_medium G hn hd0 hd hz hz2 ha hg h hscale he' hit
  have h2 : (2:ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0:ℝ) < n := by linarith
  have h := Real.log_le_log (exp_pos _) ((survival_exp hn t).trans (hit_precision G hz hit))
  rw [Real.log_exp,Real.log_mul (by norm_num) he.ne'] at h
  have h' := (div_le_iff₀ hn0).mp h
  have h'' := mul_le_mul_of_nonneg_right (Real.log_le_log (by norm_num) h2) hn0.le
  rw [Real.log_div hn0.ne' he.ne',div_mul_eq_mul_div,div_mul_eq_mul_div,one_mul]
  apply (div_le_iff₀ (by positivity : (0:ℝ) < 200*d+2)).mpr
  have hl' := (div_lt_iff₀ (by positivity : (0:ℝ) < 100*d)).mp hl
  linarith only [hl',h',h'']

end
end Transition.Small

#print axioms Transition.Small.lower_of_gap
