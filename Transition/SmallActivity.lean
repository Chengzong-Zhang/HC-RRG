import Transition.SmallActivityOverlap
import Transition.Windows

namespace Transition.Small
open P8Hardcore Finset Real Filter
open scoped Topology
noncomputable section
open Classical
set_option maxHeartbeats 650000
attribute [local instance high] stateFintype

variable {n d : ℕ} {z : ℝ}

theorem overlap_scale (C : ℝ) :
    ∀ᶠ n : ℕ in atTop, 4 * C^2 * (n * Real.log n / 32 + n) <
      ((n:ℝ)^(-(1/16):ℝ) * (n * (n:ℝ)^(-(1/8):ℝ)))^2 := by
  have ha := log_times_power (a:=5/8) (by norm_num)
  have hb := neg_power_limit (a:=5/8) (by norm_num)
  have h : Tendsto (fun n : ℕ => 4 * C^2 * (L n * power n (-(5/8)) / 32 +
      power n (-(5/8)))) atTop (𝓝 0) := by
    simpa using ((ha.div_const 32).add hb).const_mul (4*C^2)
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
  linarith only [mul_lt_mul_of_pos_right ht hn0]

theorem medium_lower (G : Graph n) [Nonempty (Fin n)] (hn : 2 ≤ n)
    (hd : ∀ i, degreeInto G univ i ≤ d) (hz : 0 < z) (hz2 : z ≤ 2)
    (hs : z * d ≤ 1 / 2) (hmed : (n:ℝ)^(-(1/8):ℝ) ≤ z)
    (hscale : 4 * (9 * (d+1:ℝ))^2 * (n * Real.log n / 32 + n) <
      ((n:ℝ)^(-(1/16):ℝ) * (n * (n:ℝ)^(-(1/8):ℝ)))^2)
    {ε : ℝ} (he : ε ≤ 1/2) {t : ℕ} (hit : Hit (law G z) (heatBath G z) ε t) :
    n * Real.log n / 32 < (t:ℝ) := by
  by_contra! ht
  obtain ⟨X,hX⟩ := overlap_exists G hz t
  let F := overlap G z X
  let q := (evolve (heatBath G z))^[t] (pointMass X)
  let μ := law G z
  let C := 9 * (d+1:ℝ)
  have hC : 0 < C := by unfold C; positivity
  have hn0 : (0:ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hsrv := survival_at_log hn ht
  have hF := overlap_lip G hz X
  have hg := small_gap G hz hd hs
  rw [gap_bridge] at hg
  have hv : variance μ F ≤ n := by
    have h := stationary_var G hz hF _ hg
    rw [div_mul_eq_mul_div,one_mul,div_le_iff₀ (by positivity : (0:ℝ) < 2*n)] at h
    linarith only [h]
  obtain ⟨hp,hk,_,_⟩ := thermal G hz
  have hclose : (mean q F - mean μ F)^2 ≤ 4 * (n * Real.log n/32 + n) :=
    (mean_close hp (time_prob hk t X) ((hit X).trans he) F).trans
      (mul_le_mul_of_nonneg_left (add_le_add ((time_var G hz hd hs hF t X).trans ht) hv)
        (by norm_num))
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

theorem lower_uniform (d : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ G : Graph n, (∀ i, degreeInto G Finset.univ i ≤ d) →
      ∀ z : ℝ, 0 < z → z ≤ 2 → z*d ≤ 1/2 →
      ∀ ε : ℝ, 0 < ε → ε ≤ 1/2 → ∀ t, Hit (law G z) (heatBath G z) ε t →
      (1/66:ℝ) * n * Real.log (n/ε) ≤ (t:ℝ) := by
  filter_upwards [eventually_ge_atTop 2,tiny_lower d,overlap_scale (9 * (d+1:ℝ))]
    with n hn htiny hscale
  letI : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  intro G hd z hz hz2 hs ε he he' t hit
  apply combined_lower G hn hz he hit
  rcases le_total z ((n:ℝ)^(-(1/8):ℝ)) with h|h
  · exact (htiny G hd z hz h ε he' t hit).le
  · exact (medium_lower G hn hd hz hz2 hs h hscale he' hit).le

end
end Transition.Small

namespace Transition
open P8Hardcore Filter
open Classical

/-- Uniform finite-graph small-activity part of Theorem 1.2.
The entropy assertion at the common endpoint belongs to the LSI argument. -/
def SmallActivitySpec : Prop :=
  ∀ d : ℕ, 0 < d → ∀ᶠ n : ℕ in atTop, ∀ G : Graph n,
    (∀ i, (G.neighborSet i).ncard ≤ d) →
    ∀ z : ℝ, 0 < z → z ≤ 1/(2*(d:ℝ)) →
    Fast G z (1/66) 4 ∧ 1/(2*(n:ℝ)) ≤ gap G z ∧ gap G z ≤ 1/(n:ℝ) ∧
    ∀ (t : ℕ) (X : State G), distAt G z t X ≤ n * Real.exp (-(t:ℝ) / (2*n))

attribute [local instance high] Small.stateFintype
theorem small_activity : SmallActivitySpec := by
  intro d hd
  filter_upwards [eventually_ge_atTop 2,Small.lower_uniform d] with n hn hlow
  letI : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  intro G hdeg z hz hz'
  have hdegree (i) : degreeInto G Finset.univ i ≤ d := by
    have h : (↑(Finset.univ.filter (G.Adj i)) : Set (Fin n)) = G.neighborSet i := by
      ext j
      simp
    have hh := hdeg i
    rw [← h,Set.ncard_coe_Finset] at hh
    exact hh
  have hd1 : (1:ℝ) ≤ d := by exact_mod_cast hd
  have hs : z*d ≤ 1/2 := by
    have h := (le_div_iff₀ (by positivity : (0:ℝ) < 2*d)).mp hz'
    linarith
  have hz2 : z ≤ 2 := by nlinarith
  refine ⟨?_,Small.small_gap G hz hdegree hs,?_,Small.small_tv G hz hdegree hs⟩
  · intro ε he he'
    obtain ⟨t,hfirst,hupper⟩ := Small.small_first G hz hdegree hs he he'
    exact ⟨t,hfirst,hlow G hdegree z hz hz2 hs ε he he' t
      ((Small.first_bridge G z ε t).mp hfirst).1,hupper⟩
  · rw [Small.gap_bridge]
    simpa only [Fintype.card_fin] using gap_upper (Fin n) G z hz

end Transition

#print axioms Transition.small_activity
#print axioms Transition.Small.joint_hamming
