import Transition.SmallActivityMarginal
namespace Transition.Local
open P8Hardcore Finset
noncomputable section
open Classical
set_option maxHeartbeats 600000
variable {V : Type} [Fintype V] (G : SimpleGraph V) (u : V → ℝ) (i j : V)

def pinZero (k : V) := if k = i then 0 else u k

theorem raw_pin (h : State (puncture G i j) → ℝ) :
    raw (puncture G i j) (pinZero u i) h =
      baseSum G u i (fun X => h (into G i j X)) := by
  rw [base_into]
  unfold raw baseSum
  rw [sum_filter]
  refine sum_congr rfl fun X _ => ?_
  by_cases hi : i ∈ X.val
  · have hz : weight (puncture G i j) (pinZero u i) X = 0 :=
      prod_eq_zero hi (by simp [pinZero] : pinZero u i i = 0)
    simp [hi,hz]
  rw [if_pos hi]
  congr 1
  apply prod_congr rfl
  intro k hk
  have hki : k ≠ i := fun e => hi (e ▸ hk)
  simp [pinZero,hki]

theorem raw_pin_spin (hu : ∀ k, 0 ≤ u k) (k : V) :
    raw (puncture G i j) (pinZero u i) (spin (puncture G i j) k) ≤ raw G u (spin G k) := by
  rw [raw_pin]
  exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
    (fun X _ _ => mul_nonneg (prod_nonneg fun l _ => hu l)
      (show 0 ≤ spin G k X by unfold spin; split <;> norm_num))

theorem raw_linear_slice (hu : ∀ k, 0 ≤ u k) (b : V → ℝ) (a : ℝ) :
    raw G u (fun X => (linear G b X - a)^2) ≤
      (1 + 2*u i) * baseSum G u i (fun X => (linear G b X - a)^2)
      + 2 * raw G u (spin G i) * (b i)^2 := by
  rw [raw_site G u i,raw_site G u i]
  unfold baseSum
  rw [mul_sum,mul_sum,sum_mul,← sum_add_distrib]
  refine sum_le_sum fun X hx => ?_
  have hi := (mem_filter.mp hx).2
  have hw : 0 ≤ weight G u X := prod_nonneg fun k _ => hu k
  have hh := mul_nonneg hw (hu i)
  by_cases ha : Available G X i
  · have he : linear G b (insertState G X i ha) = b i + linear G b X :=
      sum_insert ha.1
    have hs : spin G i (insertState G X i ha) = 1 := by simp [spin,insertState]
    simp only [dif_pos ha,he,hs,show spin G i X = 0 from if_neg hi]
    nlinarith only [mul_nonneg hh (sq_nonneg (linear G b X - a - b i))]
  · simp only [dif_neg ha,spin,if_neg hi]
    nlinarith only [mul_nonneg hh (sq_nonneg (linear G b X - a))]

end
end Transition.Local
#print axioms Transition.Local.raw_linear_slice
