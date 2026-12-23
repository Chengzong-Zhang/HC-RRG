import P8Hardcore.Model
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

namespace P8Hardcore
noncomputable section
open Classical

variable {V : Type*} [Fintype V] (G : SimpleGraph V)

def adjacencyEntry (i j : V) : ℝ := if G.Adj i j then 1 else 0

def cutCount (S T : Finset V) : ℝ := ∑ i ∈ S, ∑ j ∈ T, adjacencyEntry G i j

def degreeInto (T : Finset V) (i : V) : ℕ := (T.filter (G.Adj i)).card

/-- Walks of length at most three, including the length-zero walk. -/
def radiusThree (i : V) : Finset V :=
  Finset.univ.filter fun j =>
    j = i ∨ G.Adj i j ∨ (∃ a, G.Adj i a ∧ G.Adj a j) ∨
      (∃ a b, G.Adj i a ∧ G.Adj a b ∧ G.Adj b j)

/-- Every vertex subset of the ball spans at most as many edges as vertices.
This is the pseudoforest condition on the connected induced ball. -/
def UnicyclicBalls : Prop :=
  ∀ v : V, ∀ S : Finset V, S ⊆ radiusThree G v → cutCount G S S ≤ 2 * S.card

def commonNeighbors (i j : V) : Finset V :=
  Finset.univ.filter fun v => G.Adj i v ∧ G.Adj j v

theorem commonNeighbors_le_two (hG : UnicyclicBalls G) {i j : V} (hij : i ≠ j) :
    (commonNeighbors G i j).card ≤ 2 := by
  let J := commonNeighbors G i j
  by_contra! hc
  change 2 < J.card at hc
  have hJn : J.Nonempty := Finset.card_pos.mp (by omega)
  have hJ (v : V) (hv : v ∈ J) : G.Adj i v ∧ G.Adj j v := (Finset.mem_filter.mp hv).2
  have hi : i ∉ J := fun h => G.loopless i (hJ i h).1
  have hj : j ∉ J := fun h => G.loopless j (hJ j h).2
  have hii : i ∉ insert j J := by simp [hij, hi]
  let W := insert i (insert j J)
  have hs : W ⊆ radiusThree G i := by
    intro v hv
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _, ?_⟩
    rcases Finset.mem_insert.mp hv with h | h
    · exact Or.inl h
    · rcases Finset.mem_insert.mp h with rfl | h
      · obtain ⟨a, ha⟩ := hJn
        exact Or.inr (Or.inr (Or.inl ⟨a, (hJ a ha).1, (hJ a ha).2.symm⟩))
      · exact Or.inr (Or.inl (hJ v h).1)
  have hcard : (W.card : ℝ) = (J.card : ℝ) + 2 := by
    simp [W, Finset.card_insert_of_not_mem hii, Finset.card_insert_of_not_mem hj]
    ring
  have hd₁ : (J.card : ℝ) ≤ ∑ v ∈ W, adjacencyEntry G i v := by
    calc
      _ = ∑ v ∈ J, adjacencyEntry G i v := by
        rw [show (∑ v ∈ J, adjacencyEntry G i v) = ∑ _ ∈ J, (1 : ℝ) from
          Finset.sum_congr rfl fun v hv => if_pos (hJ v hv).1]
        simp
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (by
        intro v hv
        exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hv))
        (fun _ _ _ => by unfold adjacencyEntry; split <;> norm_num)
  have hd₂ : (J.card : ℝ) ≤ ∑ v ∈ W, adjacencyEntry G j v := by
    calc
      _ = ∑ v ∈ J, adjacencyEntry G j v := by
        rw [show (∑ v ∈ J, adjacencyEntry G j v) = ∑ _ ∈ J, (1 : ℝ) from
          Finset.sum_congr rfl fun v hv => if_pos (hJ v hv).2]
        simp
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (by
        intro v hv
        exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hv))
        (fun _ _ _ => by unfold adjacencyEntry; split <;> norm_num)
  have hdJ : (J.card : ℝ) * 2 ≤ ∑ a ∈ J, ∑ v ∈ W, adjacencyEntry G a v := by
    rw [← nsmul_eq_mul, ← Finset.sum_const]
    apply Finset.sum_le_sum
    intro a ha
    have hpair : ({i, j} : Finset V) ⊆ W := by
      intro v hv
      simp only [Finset.mem_insert, Finset.mem_singleton] at hv
      rcases hv with rfl | rfl <;> simp [W]
    calc
      2 = ∑ v ∈ ({i, j} : Finset V), adjacencyEntry G a v := by
        rw [Finset.sum_insert (show i ∉ ({j} : Finset V) by simpa using hij), Finset.sum_singleton]
        simp only [adjacencyEntry, if_pos (hJ a ha).1.symm, if_pos (hJ a ha).2.symm]
        norm_num
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hpair
        (fun _ _ _ => by unfold adjacencyEntry; split <;> norm_num)
  have hb := hG i W hs
  rw [hcard, cutCount] at hb
  change (∑ a ∈ insert i (insert j J), ∑ v ∈ W, adjacencyEntry G a v) ≤ _ at hb
  rw [Finset.sum_insert hii, Finset.sum_insert hj] at hb
  have hcr : (2 : ℝ) < J.card := by exact_mod_cast hc
  linarith

/-- A bilinear formulation of the centered rectangular operator-norm bound. -/
def CenteredRectangleBound (p : ℝ) (S T : Finset V) (b : ℝ) : Prop :=
  ∀ x y : V → ℝ,
    |∑ i ∈ S, ∑ j ∈ T, x i * (adjacencyEntry G i j - p) * y j| ≤
      b * Real.sqrt (∑ i ∈ S, (x i)^2) * Real.sqrt (∑ j ∈ T, (y j)^2)

def RegularGraphEvent {n : ℕ} (G : Graph n) (d : ℕ) (C₀ C₁ C₂ : ℝ) : Prop :=
  let p : ℝ := (d : ℝ) / n
  UnicyclicBalls G ∧
    (∀ S T : Finset (Fin n),
      cutCount G S T ≤ C₁ * (p * S.card * T.card + ell d * ((S.card : ℝ) + T.card)) ∧
      (C₀ * ell d ≤ p * (min S.card T.card : ℝ) → p * S.card * T.card / 2 ≤ cutCount G S T)) ∧
    ∀ D : ℕ, ell d ≤ D → D ≤ d →
      (∀ W : Finset (Fin n), (W.card : ℝ) ≤ 3 * D / p →
        (∀ i ∈ W, degreeInto G W i ≤ D) →
        CenteredRectangleBound G p W W (C₂ * Real.sqrt (D * ell d))) ∧
      (∀ S T : Finset (Fin n), Disjoint S T → ((S.card : ℝ) + T.card) ≤ 3 * D / p →
        (∀ i ∈ S, degreeInto G T i ≤ D) → (∀ j ∈ T, degreeInto G S j ≤ D) →
        CenteredRectangleBound G p S T (C₂ * Real.sqrt (D * ell d)))

def RandomRegularGraphEstimates : Prop :=
  ∃ C₀ C₁ C₂ : ℝ, 0 < C₀ ∧ 0 < C₁ ∧ 0 < C₂ ∧ ∃ D : ℕ, 0 < D ∧
    ∀ d ≥ D, WithHighProbabilityDegree d fun _ G => RegularGraphEvent G d C₀ C₁ C₂

/-- Squared Schur bound for the absolute row and column budgets of a
finite matrix, as used for the discarded terms in the graph estimates. -/
theorem bilinear_sq_le_row_column_sums {I J : Type*} [Fintype I] [Fintype J]
    (M : I → J → ℝ) (x : I → ℝ) (y : J → ℝ) (R C : ℝ) (hR : 0 ≤ R)
    (hrow : ∀ i, ∑ j, |M i j| ≤ R) (hcol : ∀ j, ∑ i, |M i j| ≤ C) :
    (∑ i, ∑ j, x i * M i j * y j)^2 ≤ (R * ∑ i, (x i)^2) * (C * ∑ j, (y j)^2) := by
  let a (z : I × J) := |x z.1| * Real.sqrt |M z.1 z.2|
  let b (z : I × J) := |y z.2| * Real.sqrt |M z.1 z.2|
  have ha : (∑ z : I × J, (a z)^2) ≤ R * ∑ i, (x i)^2 := by
    simp only [a, Fintype.sum_prod_type, mul_pow, sq_abs, Real.sq_sqrt (abs_nonneg _),
      ← Finset.mul_sum]
    calc
      _ ≤ ∑ i, (x i)^2 * R := Finset.sum_le_sum fun i _ =>
        mul_le_mul_of_nonneg_left (hrow i) (sq_nonneg _)
      _ = _ := by rw [← Finset.sum_mul, mul_comm]
  have hb : (∑ z : I × J, (b z)^2) ≤ C * ∑ j, (y j)^2 := by
    simp only [b, Fintype.sum_prod_type, mul_pow, sq_abs, Real.sq_sqrt (abs_nonneg _)]
    rw [Finset.sum_comm]
    simp only [← Finset.mul_sum]
    calc
      _ ≤ ∑ j, (y j)^2 * C := Finset.sum_le_sum fun j _ =>
        mul_le_mul_of_nonneg_left (hcol j) (sq_nonneg _)
      _ = _ := by rw [← Finset.sum_mul, mul_comm]
  have hsum : |∑ i, ∑ j, x i * M i j * y j| ≤ ∑ z : I × J, a z * b z := by
    let F (z : I × J) := x z.1 * M z.1 z.2 * y z.2
    have hsum' : (∑ z, F z) = ∑ i, ∑ j, x i * M i j * y j := by
      rw [Fintype.sum_prod_type]
    rw [← hsum']
    refine (Finset.abs_sum_le_sum_abs F Finset.univ).trans ?_
    apply Finset.sum_le_sum
    intro z _
    change |F z| ≤ a z * b z
    apply le_of_eq
    have hs := Real.sq_sqrt (abs_nonneg (M z.1 z.2))
    simp only [F, abs_mul, a, b]
    calc
      _ = |x z.1| * (Real.sqrt |M z.1 z.2|)^2 * |y z.2| := by rw [hs]
      _ = _ := by ring
  have hx : 0 ≤ ∑ z : I × J, (b z)^2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hR' : 0 ≤ R * ∑ i, (x i)^2 :=
    mul_nonneg hR (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have hfirst :=
    pow_le_pow_left₀ (abs_nonneg (∑ i, ∑ j, x i * M i j * y j)) hsum 2
  rw [sq_abs] at hfirst
  exact hfirst.trans ((Finset.sum_mul_sq_le_sq_mul_sq Finset.univ a b).trans
    (mul_le_mul ha hb hx hR'))

end
end P8Hardcore
