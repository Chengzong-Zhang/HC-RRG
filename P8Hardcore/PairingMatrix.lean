import P8Hardcore.PairingConcentration

namespace P8Hardcore.Pairing

noncomputable section
open Classical

variable {n d : ℕ}

/-- Pairing adjacency with two contributions from every loop, one per
half-edge, as in the configuration-model matrix of the manuscript. -/
def adjacencyMultiplicity (p : Pairing (HalfEdge n d)) (i j : Fin n) : ℝ :=
  ∑ a : Fin d, if (p.val (i, a)).1 = j then 1 else 0

def matrixStatistic (p : Pairing (HalfEdge n d)) (Q : Fin n → Fin n → ℝ) : ℝ :=
  ∑ i, ∑ j, adjacencyMultiplicity p i j * Q i j

def matrixCenter (n d : ℕ) (Q : Fin n → Fin n → ℝ) : ℝ :=
  ((d : ℝ)^2 * (∑ i, ∑ j, Q i j) - (d : ℝ) * (∑ i, Q i i)) / ((n : ℝ) * d - 1)

def liftMatrixWeight (Q : Fin n → Fin n → ℝ) (a b : HalfEdge n d) : ℝ := 2 * Q a.1 b.1

theorem totalWeight_liftMatrix (p : Pairing (HalfEdge n d)) (Q : Fin n → Fin n → ℝ) :
    totalWeight (liftMatrixWeight Q) p = matrixStatistic p Q := by
  unfold totalWeight liftMatrixWeight matrixStatistic adjacencyMultiplicity
  rw [← Finset.mul_sum, mul_div_cancel_left₀ _ (by norm_num), Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro i _
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  symm
  rw [Finset.sum_eq_single (p.val (i, a)).1]
  · simp
  · intro j _ hj
    rw [if_neg hj.symm, zero_mul]
  · simp

private theorem partnerMean_eq {A : Type*} [Fintype A] (q : A → A → ℝ) :
    partnerMean q = ((∑ a, ∑ b, q a b) - (∑ a, q a a)) / (2 * ((Fintype.card A : ℝ) - 1)) := by
  unfold partnerMean
  rw [← Finset.sum_sub_distrib, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro a _
  have he : (∑ b, if a = b then q a a else 0) = q a a := by simp
  rw [← he, ← Finset.sum_sub_distrib, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro b _
  by_cases h : a = b
  · subst b
    simp
  · rw [if_pos h, if_neg h, sub_zero]

theorem partnerMean_liftMatrix (Q : Fin n → Fin n → ℝ) :
    partnerMean (liftMatrixWeight (d := d) Q) = matrixCenter n d Q := by
  rw [partnerMean_eq]
  simp only [liftMatrixWeight, Fintype.sum_prod_type, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, Fintype.card_prod, Nat.cast_mul]
  simp only [← Finset.mul_sum]
  unfold matrixCenter
  calc
    _ = (2 * ((d : ℝ)^2 * (∑ i, ∑ j, Q i j) - (d : ℝ) * (∑ i, Q i i))) /
        (2 * ((n : ℝ) * d - 1)) := by congr 1; ring
    _ = _ := mul_div_mul_left _ _ (by norm_num)

theorem pairVarianceProxy_liftMatrix (Q : Fin n → Fin n → ℝ) :
    pairVarianceProxy (liftMatrixWeight (d := d) Q) =
      (2 * (d : ℝ)^2 * ∑ i, ∑ j, (Q i j)^2) / ((n : ℝ) * d - 1) := by
  simp only [pairVarianceProxy, liftMatrixWeight, mul_pow, Fintype.sum_prod_type, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Fintype.card_prod, Nat.cast_mul]
  simp only [← Finset.mul_sum]
  calc
    _ = (2 * (2 * (d : ℝ)^2 * ∑ i, ∑ j, (Q i j)^2)) / (2 * ((n : ℝ) * d - 1)) := by
      congr 1
      ring
    _ = _ := mul_div_mul_left _ _ (by norm_num)

private theorem matrix_variance_estimate (n d F : ℝ)
    (hn : 0 < n) (hd : 0 < d) (hnd : 2 ≤ n * d) (hF : 0 ≤ F) :
    (2 * d^2 * F) / (n * d - 1) ≤ 4 * (d / n * F) := by
  rw [div_mul_eq_mul_div, ← mul_div_assoc]
  apply (div_le_div_iff₀ (by linarith : 0 < n * d - 1) hn).mpr
  have hp := mul_nonneg (show 0 ≤ n * d - 2 by linarith) (mul_nonneg hd.le hF)
  linarith only [hp]

set_option maxHeartbeats 1400000 in
private theorem pairing_matrix_bernstein_nonempty [Nonempty (Pairing (HalfEdge n d))] (hN : 1 < n * d)
    (Q : Fin n → Fin n → ℝ) (hQ : ∀ i j, Q i j = Q j i)
    (M : ℝ) (hM : 0 < M) (hMQ : ∀ i j, |Q i j| ≤ M) (z : ℝ) (hz : 0 < z) :
    uniformPairingTail (fun p => matrixStatistic (n := n) (d := d) p Q - matrixCenter n d Q) z ≤
      4 * Real.exp (-(z^2 / (128 * ((d : ℝ) / n * (∑ i, ∑ j, (Q i j)^2) + M * z)))) := by
  have hcard : Fintype.card (HalfEdge n d) = n * d := by simp [HalfEdge]
  have hN' : 1 < (Fintype.card (HalfEdge n d) : ℝ) := by rw [hcard]; exact_mod_cast hN
  have hnd : 2 ≤ (n : ℝ) * d := by
    have hh : 2 ≤ n * d := hN
    exact_mod_cast hh
  have hn : 0 < (n : ℝ) := by
    have hh : 0 < n := Nat.pos_of_ne_zero (fun h => by simp [h] at hN)
    exact_mod_cast hh
  have hd : 0 < (d : ℝ) := by
    have hh : 0 < d := Nat.pos_of_ne_zero (fun h => by simp [h] at hN)
    exact_mod_cast hh
  let q := liftMatrixWeight (d := d) Q
  let F := ∑ i, ∑ j, (Q i j)^2
  have hF : 0 ≤ F := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hV' : pairVarianceProxy q ≤ 4 * ((d : ℝ) / n * F) :=
    (pairVarianceProxy_liftMatrix Q).le.trans (matrix_variance_estimate n d F hn hd hnd hF)
  exact pairing_bernstein_of_statistic q (fun p => matrixStatistic p Q) (matrixCenter n d Q)
    (fun p => totalWeight_liftMatrix p Q) (partnerMean_liftMatrix Q)
    (fun a b => congrArg (2 * ·) (hQ a.1 b.1))
    M hM (fun a b => by
      simp only [q, liftMatrixWeight, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
      exact mul_le_mul_of_nonneg_left (hMQ a.1 b.1) (by norm_num)) hN'
    ((d : ℝ) / n * F) hV' z hz

/-- Configuration-model matrix concentration, with the diagonal
correction in the center and the Frobenius and entrywise budgets.
The absolute constant in the exponential is 1/128. -/
theorem pairing_matrix_bernstein (hN : 1 < n * d) (heven : Even (n * d))
    (Q : Fin n → Fin n → ℝ) (hQ : ∀ i j, Q i j = Q j i)
    (M : ℝ) (hM : 0 < M) (hMQ : ∀ i j, |Q i j| ≤ M) (z : ℝ) (hz : 0 < z) :
    uniformPairingTail (fun p => matrixStatistic (n := n) (d := d) p Q - matrixCenter n d Q) z ≤
      4 * Real.exp (-(z^2 / (128 * ((d : ℝ) / n * (∑ i, ∑ j, (Q i j)^2) + M * z)))) := by
  have hcard : Even (Fintype.card (HalfEdge n d)) := by simpa [HalfEdge] using heven
  letI := nonempty_pairing_of_even_card hcard
  exact pairing_matrix_bernstein_nonempty hN Q hQ M hM hMQ z hz

end
end P8Hardcore.Pairing
