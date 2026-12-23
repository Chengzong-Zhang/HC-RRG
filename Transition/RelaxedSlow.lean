import Transition.RelaxedForce
import Transition.RelaxedWeight
import Transition.ExitTV

namespace Transition.Relaxed
open P8Hardcore Finset Transition.ExitPath
noncomputable section
open Classical
variable {V : Type} [Fintype V] [Nonempty V] (G : SimpleGraph V) (S X : State G)

theorem raw_shell (j : ℕ) (z : ℝ) :
    raw G S (fun _ => z) (shell G S j) = layerWeight G S (graph G S) j z := by
  unfold raw shell layerWeight
  refine sum_congr ?_ (fun _ _ => rfl)
  ext Y
  simp only [mem_filter]

theorem layer_exit {z : ℝ} (hz : 0 < z) (hs : S.val ⊆ X.val) (j t : ℕ)
    {a : ℝ} (ha : 0 < a)
    (hl : a * (1+z)^S.val.card ≤ raw G S (fun _ => z) (retain G S j X)) :
    leave (heatBath G z) (fun Y => (Y.val \ S.val).card ≤ j) t X ≤
      t * W G S false j z / a := by
  have hz' : 0 < 1+z := by linarith
  have hp : 0 < partition (graph G S) (fun _ => z) := partition_pos _ _ fun _ => hz.le
  have hb := pow_pos hz' S.val.card
  have hl' := lt_of_lt_of_le (mul_pos ha hb) hl
  have hc : 0 < mass (hardCore (graph G S) (fun _ => z)) (retain G S j X) := by
    rw [mass_eq_raw]
    exact div_pos hl' hp
  have h := conditioned_exterior G S (fun _ => hz) (inside_increasing G S j)
    (inside_boundary G S (fun _ => hz) j) t X hs hc
  rw [bath_eq_heatBath G hz] at h
  refine le_trans h ?_
  change t * mass (hardCore (graph G S) (fun _ => z)) (shell G S j) /
    mass (hardCore (graph G S) (fun _ => z)) (retain G S j X) ≤ _
  rw [mass_eq_raw,mass_eq_raw,← mul_div_assoc,div_div_div_cancel_right₀ hp.ne']
  have he : raw G S (fun _ => z) (shell G S j) = W G S false j z * (1+z)^S.val.card := by
    rw [W_layer G S false _ (relaxed_rule G S) j hz',div_mul_cancel₀ _ hb.ne']
    exact raw_shell G S j z
  rw [he,div_le_div_iff₀ hl' ha]
  have hm := mul_le_mul_of_nonneg_left hl
    (mul_nonneg (Nat.cast_nonneg t) (W_nonneg G S false j hz.le))
  linarith

/-- R2, §20. Additional occupied sites may be anywhere outside S
as long as X is an independent superset with at most j extra sites. -/
theorem maximum_exit {z : ℝ} (hz : 1 ≤ z) (hs : S.val ⊆ X.val) (j t : ℕ)
    (hj : (X.val \ S.val).card ≤ j) :
    leave (heatBath G z) (fun Y => (Y.val \ S.val).card ≤ j) t X ≤ t * W G S false j z := by
  have hpos : 0 < z := by linarith
  have h := retain_lower G S (u:=fun _ => z) (fun _ => hpos) j X hs hj
  simp only [prod_const] at h
  refine le_trans (layer_exit G S X hpos hs j t (a:=1) zero_lt_one ?_) (div_one _).le
  rw [one_mul]
  exact (le_mul_of_one_le_right (by positivity) (one_le_pow₀ hz)).trans h

theorem maximum_tv {z : ℝ} (hz : 1 ≤ z) (hs : S.val ⊆ X.val) (j t : ℕ)
    (hj : (X.val \ S.val).card ≤ j) :
    1 - mass (hardCore G (fun _ => z)) (fun Y => (Y.val \ S.val).card ≤ j) - t * W G S false j z ≤
      totalVariation ((evolve (heatBath G z))^[t] (pointMass X)) (hardCore G (fun _ => z)) := by
  have hpos : 0 < z := by linarith
  have hp : IsKernel (heatBath G z) := by
    rw [← bath_eq_heatBath G hpos]
    exact scan_kernel (fun _ => hpos) _
  have hm : IsProbability (hardCore G (fun _ => z)) :=
    ⟨fun x => (hardCore_pos _ _ (fun _ => hpos) x).le,hardCore_sum _ _ (fun _ => hpos.le)⟩
  exact (sub_le_sub_left (maximum_exit G S X hz hs j t hj) _).trans
    (tv_lower hp hm _ t X)

/-- R2, §5. The extra bits cost at most a factor 2^|X\S| against a specified inner layer. -/
theorem inner_exit {z : ℝ} (hz : 1 ≤ z) (hs : S.val ⊆ X.val) (i j t : ℕ)
    (hj : i + (X.val \ S.val).card ≤ j) (hi : 0 < W G S false i z) :
    leave (heatBath G z) (fun Y => (Y.val \ S.val).card ≤ j) t X ≤
      t * W G S false j z / (W G S false i z / (2:ℝ)^(X.val \ S.val).card) := by
  have hzpos : 0 < z := by linarith
  refine layer_exit G S X hzpos hs j t (by positivity) ?_
  rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity),mul_comm _ ((2:ℝ)^_),
    W_layer G S false _ (relaxed_rule G S) i (by linarith : 0 < 1+z),div_mul_cancel₀ _ (by positivity)]
  rw [← raw_shell]
  exact retain_inner G S X hs hz hj
end
end Transition.Relaxed
