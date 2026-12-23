import Transition.RelaxedWeight

namespace Transition.Relaxed
noncomputable section
open Classical Finset P8Hardcore

private theorem odds_square_decreases {u v : ℝ} (hu : 1 ≤ u) (hv : u ≤ v) :
    v * ((1+v)⁻¹)^2 ≤ u * ((1+u)⁻¹)^2 := by
  rw [inv_pow,inv_pow,← div_eq_mul_inv,← div_eq_mul_inv]
  apply (div_le_div_iff₀ (by nlinarith : 0 < (1+v)^2) (by nlinarith : 0 < (1+u)^2)).mpr
  have huv : 1 ≤ u*v := one_le_mul_of_one_le_of_one_le hu (hu.trans hv)
  have h := mul_nonneg (sub_nonneg.mpr hv) (sub_nonneg.mpr huv)
  nlinarith only [h]

theorem normalized_power_decreases {u v : ℝ} (hu : 1 ≤ u) (hv : u ≤ v)
    {j k : ℕ} (hk : 2*j ≤ k) :
    v^j * ((1+v)⁻¹)^k ≤ u^j * ((1+u)⁻¹)^k := by
  have hu' : 0 < 1+u := by linarith
  have hv' : 0 < 1+v := by linarith
  have hv₀ : 0 ≤ v := zero_le_one.trans (hu.trans hv)
  have h := pow_le_pow_left₀ (by positivity : 0 ≤ v*((1+v)⁻¹)^2)
    (odds_square_decreases hu hv) j
  have h' := pow_le_pow_left₀ (inv_nonneg.mpr hv'.le)
    (inv_anti₀ hu' (add_le_add_left hv 1)) (k-2*j)
  have he : ∀ z : ℝ, z^j*((1+z)⁻¹)^k =
      (z*((1+z)⁻¹)^2)^j * ((1+z)⁻¹)^(k-2*j) := by
    intro z
    rw [mul_pow,← pow_mul,mul_assoc,← pow_add,Nat.add_sub_of_le hk]
  rw [he v,he u]
  exact mul_le_mul h h' (by positivity) (by positivity)

variable {V : Type} [Fintype V] (G : SimpleGraph V) (S : State G)

theorem all_layer_hits_of_small_weight (σ : Bool) (j : ℕ) {u : ℝ} (hu : 1 ≤ u)
    (hsmall : W G S σ j u ≤ (u*((1+u)⁻¹)^2)^j)
    {B : Finset V} (hB : B ∈ layers G S.val σ j) :
    2*j ≤ (hits G S B).card := by
  by_contra! hk
  have hlt := pow_lt_pow_right_of_lt_one₀
    (by positivity : 0 < (1+u)⁻¹) (by
      exact inv_lt_one_of_one_lt₀ (by linarith : 1 < 1+u)) hk
  have hu' : 0 < u := zero_lt_one.trans_le hu
  have hterm := mul_lt_mul_of_pos_left hlt (pow_pos hu' j)
  rw [pow_mul,← mul_pow] at hterm
  have hB' : u^j*((1+u)⁻¹)^(hits G S B).card ≤ W G S σ j u :=
    by
      unfold W
      exact single_le_sum (f := fun A => u^j*((1+u)⁻¹)^(hits G S A).card)
        (fun _ _ => by positivity) hB
  exact (not_lt_of_ge (hB'.trans hsmall)) hterm

/-- A bound at one activity implies the same bound on the whole unbounded
larger-activity interval when its size forces at least two hits per insertion. -/
theorem layer_weight_antitone_above (σ : Bool) (j : ℕ) {u v : ℝ}
    (hu : 1 ≤ u) (hv : u ≤ v)
    (hsmall : W G S σ j u ≤ (u*((1+u)⁻¹)^2)^j) :
    W G S σ j v ≤ W G S σ j u :=
  sum_le_sum fun _ hB =>
    normalized_power_decreases hu hv (all_layer_hits_of_small_weight G S σ j hu hsmall hB)

theorem low_total_weight_antitone (A : Finset (State G)) {u v : ℝ}
    (hu : 1 ≤ u) (hv : u ≤ v) (hA : ∀ X ∈ A, 2*X.val.card ≤ S.val.card) :
    (∑ X ∈ A, v^X.val.card * ((1+v)⁻¹)^S.val.card) ≤
      ∑ X ∈ A, u^X.val.card * ((1+u)⁻¹)^S.val.card :=
  sum_le_sum fun X hX => normalized_power_decreases hu hv (hA X hX)

end
end Transition.Relaxed

#print axioms Transition.Relaxed.layer_weight_antitone_above
