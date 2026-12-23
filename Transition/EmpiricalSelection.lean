import Transition.TiltResidualLimit

namespace Transition.Empirical
open Classical Finset P8Hardcore Filter
open scoped Topology
noncomputable section

/-- A positive-mass event contains a configuration satisfying all finitely
many empirical residual tests once their aggregate squared error is small. -/
theorem select_residuals {Ω J : Type*} [Fintype Ω]
    (μ : Ω → ℝ) (hμ : ∀ X, 0 ≤ μ X) (E : Ω → Prop) (tests : Finset J)
    (a : J → Ω → ℝ) {ε : ℝ} (hε : 0 < ε)
    (h : (∑ j ∈ tests, mean μ (fun X => (a j X)^2)) <
      ε^2 * mean μ (fun X => if E X then 1 else 0)) :
    ∃ X, E X ∧ ∀ j ∈ tests, |a j X| < ε := by
  by_contra! hbad
  have hp (X : Ω) : ε^2 * (if E X then 1 else 0) ≤ ∑ j ∈ tests, (a j X)^2 := by
    by_cases hE : E X
    · obtain ⟨j,hj,he⟩ := hbad X hE
      rw [if_pos hE,mul_one]
      have hj' := pow_le_pow_left₀ hε.le he 2
      rw [sq_abs] at hj'
      exact hj'.trans
        (single_le_sum (f := fun j => (a j X)^2) (fun j _ => sq_nonneg _) hj)
    · simp only [if_neg hE,mul_zero]
      exact sum_nonneg fun j _ => sq_nonneg _
  apply (not_le_of_gt h)
  unfold mean
  rw [mul_sum, sum_comm]
  refine sum_le_sum fun X _ => ?_
  rw [← mul_sum, mul_left_comm]
  exact mul_le_mul_of_nonneg_left (hp X) (hμ X)

/-- A diagonal extraction can retain a prescribed positive-mass event while
making every test residual vanish. The configuration spaces may vary. -/
theorem diagonal_selection {Ω : ℕ → Type} [∀ i, Fintype (Ω i)]
    (μ : ∀ i, Ω i → ℝ) (hμ : ∀ i X, 0 ≤ μ i X) (E : ∀ i, Ω i → Prop)
    (a : ∀ i, ℕ → Ω i → ℝ) {η : ℝ} (hη : 0 < η)
    (hE : ∀ᶠ i : ℕ in atTop, η ≤ mean (μ i) (fun X => if E i X then 1 else 0))
    (ha : ∀ j, Tendsto (fun i => mean (μ i) (fun X => (a i j X)^2)) atTop (𝓝 0)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ X : ∀ k, Ω (φ k),
      (∀ k, E (φ k) (X k)) ∧
      ∀ j, Tendsto (fun k => a (φ k) j (X k)) atTop (𝓝 0) := by
  let ε (k : ℕ) := ((k:ℝ)+1)⁻¹
  have hε (k : ℕ) : 0 < ε k := by dsimp [ε]; positivity
  have hchoose (k : ℕ) : ∀ᶠ i : ℕ in atTop,
      ∃ X, E i X ∧ ∀ j ∈ range (k+1), |a i j X| < ε k := by
    have hs := tendsto_finset_sum (range (k+1)) (fun j _ => ha j)
    simp only [sum_const_zero] at hs
    filter_upwards [hE, hs.eventually (gt_mem_nhds (mul_pos (sq_pos_of_pos (hε k)) hη))]
      with i hEi hsi
    exact select_residuals (μ i) (hμ i) (E i) _ (a i) (hε k)
      (hsi.trans_le (mul_le_mul_of_nonneg_left hEi (sq_nonneg _)))
  choose M hM using fun k => eventually_atTop.mp (hchoose k)
  let φ : ℕ → ℕ := Nat.rec (M 0) (fun k x => max (x+1) (M (k+1)))
  have hφ (k : ℕ) : M k ≤ φ k := by
    cases k
    · exact le_rfl
    · exact le_max_right _ _
  have hmono : StrictMono φ := strictMono_nat_of_lt_succ fun k =>
    (Nat.lt_succ_self (φ k)).trans_le (le_max_left _ _)
  choose X hX using fun k => hM k (φ k) (hφ k)
  refine ⟨φ,hmono,X,fun k => (hX k).1,?_⟩
  intro j
  have heps : Tendsto ε atTop (𝓝 0) :=
    (tendsto_atTop_add_const_right atTop 1 (tendsto_natCast_atTop_atTop (R := ℝ))).inv_tendsto_atTop
  have he : Tendsto (fun k => |a (φ k) j (X k)|) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds heps
      (Eventually.of_forall fun _ => abs_nonneg _) (by
        filter_upwards [eventually_ge_atTop j] with k hk
        exact ((hX k).2 j (mem_range.mpr (Nat.lt_succ_of_le hk))).le)
  exact (tendsto_zero_iff_abs_tendsto_zero _).mpr he

end
end Transition.Empirical

#print axioms Transition.Empirical.diagonal_selection
