import Transition.SmallActivityTree
import Transition.SmallActivitySliceVar
namespace Transition.Local
open P8Hardcore Finset
noncomputable section
open Classical
set_option maxHeartbeats 650000
variable {V : Type} [Fintype V] (G : SimpleGraph V) (u : V → ℝ)

theorem raw_forest (ha : G.IsAcyclic) (hu : ∀ k, 0 ≤ u k) (hx : ∀ k, u k ≤ 2) (b : V → ℝ) :
    let a := mean (hardCore G u) (linear G b)
    raw G u (fun X => (linear G b X - a)^2) ≤
      100 * ∑ k, raw G u (spin G k) * (b k)^2 := by
  have h := mul_le_mul_of_nonneg_left (forest_variance G ha u hu hx b)
    (partition_pos G u hu).le
  rw [mul_left_comm, mul_sum] at h
  simp only [raw_normal G u hu, mul_assoc, variance, prob] at h ⊢
  exact h

theorem single_variance (i j : V) (ha : (puncture G i j).IsAcyclic) (hu : ∀ k, 0 ≤ u k)
    (hx : ∀ k, u k ≤ 2) (b : V → ℝ) :
    variance (hardCore G u) (linear G b) ≤ 502 * ∑ k, prob G u k * (b k)^2 := by
  let H := puncture G i j
  let v := pinZero u i
  have hv (k) : 0 ≤ v k := by unfold v pinZero; split; exact le_rfl; exact hu k
  have hv' (k) : v k ≤ 2 := by unfold v pinZero; split; norm_num; exact hx k
  let a := mean (hardCore H v) (linear H b)
  let T := ∑ k, raw G u (spin G k) * (b k)^2
  have ht (k : V) : 0 ≤ raw G u (spin G k) * (b k)^2 := by
    rw [raw_normal G u hu]
    exact mul_nonneg (mul_nonneg (partition_pos G u hu).le (prob_nonneg G u k hu)) (sq_nonneg _)
  have he : baseSum G u i (fun X => (linear G b X - a)^2) ≤ 100*T := by
    have hr := raw_forest H v ha hv hv' b
    dsimp only [H,v] at hr
    rw [raw_pin] at hr
    refine hr.trans (mul_le_mul_of_nonneg_left ?_ (by norm_num : (0:ℝ) ≤ 100))
    exact sum_le_sum fun k _ => mul_le_mul_of_nonneg_right
      (raw_pin_spin G u i j hu k) (sq_nonneg _)
  have ht' : 0 ≤ T := sum_nonneg fun k _ => ht k
  have hc : raw G u (fun X => (linear G b X - a)^2) ≤ 502*T := by
    refine (raw_linear_slice G u i hu b a).trans ?_
    have h1 := (mul_le_mul_of_nonneg_left he
      (by linarith [hu i] : 0 ≤ 1+2*u i)).trans
      (mul_le_mul_of_nonneg_right (by linarith [hx i] : 1+2*u i ≤ 5) (by positivity))
    have h2 : raw G u (spin G i) * (b i)^2 ≤ T :=
      single_le_sum (f:=fun k => raw G u (spin G k) * (b k)^2) (fun k _ => ht k) (mem_univ i)
    linarith only [h1,h2]
  have hT : T = partition G u * (∑ k, prob G u k * (b k)^2) := by
    simp only [T,mul_sum,raw_normal G u hu,prob,mul_assoc]
  rw [hT,raw_normal G u hu,mul_left_comm (502:ℝ)] at hc
  exact (Small.variance_compare (hc_prob G u hu) _ a).trans
    (le_of_mul_le_mul_left hc (partition_pos G u hu))

end
end Transition.Local
#print axioms Transition.Local.single_variance
