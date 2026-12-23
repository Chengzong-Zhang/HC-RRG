import Transition.SmallActivityGreenPoisson
namespace Transition.Green
open P8Hardcore Finset Real Local
noncomputable section
open Classical
set_option maxHeartbeats 850000
variable {V : Type} [Fintype V] (G : SimpleGraph V) (u σ : V → ℝ)

theorem adjacency {d : ℕ} (hd : DegreeLE G d) (b : V → ℝ) :
    (∑ i, ∑ j, if G.Adj i j then b i*b j else 0) ≤ d * ∑ i, b i ^ 2 := by
  have h1 : (∑ i, ∑ j, if G.Adj i j then b i^2 else 0) ≤ d * ∑ i, b i ^ 2 := by
    rw [mul_sum]
    refine sum_le_sum fun i _ => ?_
    rw [← sum_filter,sum_const,nsmul_eq_mul]
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
    apply Nat.cast_le.mpr
    have he : ((univ.filter (G.Adj i)) : Set V) = G.neighborSet i := by ext; simp
    have h := hd i
    rw [← he,Set.ncard_coe_Finset] at h
    exact h
  have h2 : (∑ i, ∑ j, if G.Adj i j then b j^2 else 0) ≤ d * ∑ i, b i ^ 2 := by
    rw [sum_comm]
    exact le_trans (sum_le_sum fun i _ => sum_le_sum fun j _ =>
      le_of_eq (by rw [G.adj_comm j i])) h1
  have hh := add_le_add h1 h2
  apply le_of_mul_le_mul_left _ (by norm_num : (0:ℝ) < 2)
  rw [two_mul ((d:ℝ)*_)]
  refine le_trans ?_ hh
  simp only [mul_sum,← sum_add_distrib]
  exact sum_le_sum fun i _ => sum_le_sum fun j _ => by
    by_cases ha : G.Adj i j
    · rw [if_pos ha,if_pos ha,if_pos ha]; linarith only [sq_nonneg (b i-b j)]
    simp [ha]

def pairing (a : V → ℝ) (g : Field G) :=
  ∑ i, ∑ X, hardCore G u X * (u i * (g i X * a i))

theorem adjacency_energy {d : ℕ} (hd : DegreeLE G d) (hu : ∀ i, 0 < u i)
    (hu' : ∀ i, u i ≤ 1.05) (g : Field G) :
    (∑ i, ∑ X, hardCore G u X *
      (u i * (g i X * ∑ j, if G.Adj i j then u j * g j X else 0))) ≤
      2*d * E G u g := by
  unfold E
  rw [sum_comm,sum_comm (s := (univ : Finset V)),mul_sum]
  refine sum_le_sum fun X _ => ?_
  rw [← mul_sum,← mul_sum,mul_left_comm (2*d:ℝ)]
  apply mul_le_mul_of_nonneg_left _ (hardCore_pos G u hu X).le
  have h := adjacency G hd (fun i => u i * g i X)
  refine le_trans ?_ (h.trans ?_)
  · refine sum_le_sum fun i _ => ?_
    rw [mul_sum,mul_sum]
    refine sum_le_sum fun j _ => ?_
    by_cases ha : G.Adj i j <;> simp [ha,mul_assoc]
  rw [mul_assoc (2:ℝ),mul_left_comm (2:ℝ),mul_sum _ _ (2:ℝ)]
  refine mul_le_mul_of_nonneg_left (sum_le_sum fun i _ => ?_) (Nat.cast_nonneg d)
  have ht := mul_le_mul_of_nonneg_right (show u i ≤ 2 by linarith [hu' i])
    (mul_nonneg (hu i).le (sq_nonneg (g i X)))
  linarith only [ht]

theorem pairing_young (hu : ∀ i, 0 < u i) (hu' : ∀ i, u i ≤ 1.05)
    (a : V → ℝ) (g : Field G) {γ : ℝ} (_hγ : 0 < γ) :
    γ*pairing G u a g ≤ γ^2/4 * E G u g + 2 * ∑ i, a i^2 := by
  unfold pairing E
  rw [mul_sum,mul_sum,mul_sum,← sum_add_distrib]
  refine sum_le_sum fun i _ => ?_
  rw [show 2*(a i)^2 = ∑ X, hardCore G u X * (2*(a i)^2)
    by rw [← sum_mul,hardCore_sum G u (fun j => (hu j).le),one_mul],
    mul_sum,mul_sum,← sum_add_distrib]
  refine sum_le_sum fun X _ => ?_
  rw [mul_left_comm γ,mul_left_comm (γ^2/4),← mul_add]
  apply mul_le_mul_of_nonneg_left _ (hardCore_pos G u hu X).le
  linarith only [mul_nonneg (hu i).le (sq_nonneg (γ*g i X-2*a i)),
    mul_le_mul_of_nonneg_right (show u i ≤ 2 by linarith [hu' i]) (sq_nonneg (a i))]
end
end Transition.Green
#print axioms Transition.Green.adjacency_energy
#print axioms Transition.Green.pairing_young