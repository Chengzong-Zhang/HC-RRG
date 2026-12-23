import Transition.EmpiricalLocal

namespace Transition.Empirical
open P8Hardcore Finset Part Local
noncomputable section
open Classical
attribute [local instance high] Small.stateFintype

variable {n : ℕ} (G : Graph n)

/-- The receiving root sees every nearby test originally centered at a
vertex in its ball. -/
def rerootTest (r : ℕ) (ψ : Fin n → Fin n → State G → ℝ) (j : Fin n) (X : State G) :=
  ∑ i ∈ ball G r j, ψ i j X

theorem rerootTest_local {r k : ℕ} {ψ : Fin n → Fin n → State G → ℝ}
    (hψ : ∀ j, IsLocalTest G k (fun i => ψ i j)) :
    IsLocalTest G (r+k) (rerootTest G r ψ) := by
  intro j X Y hXY
  refine sum_congr rfl fun i hi => ?_
  exact hψ j i X Y (hXY.shift (mem_filter.mp hi).2 le_rfl)

theorem rerootTest_bound {d r : ℕ} (hd : DegreeLE G d) {M : ℝ} (hM : 0 ≤ M)
    (ψ : Fin n → Fin n → State G → ℝ) (hψ : ∀ i j X, |ψ i j X| ≤ M) (j : Fin n) (X : State G) :
    |rerootTest G r ψ j X| ≤ ((d+1)^r:ℕ)*M := by
  unfold rerootTest
  refine (abs_sum_le_sum_abs _ _).trans ?_
  refine (sum_le_sum fun i _ => hψ i j X).trans ?_
  rw [sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Spread.ball_card G hd j r)) hM

theorem reroot_residual (r : ℕ) (K : Fin n → State G → State G → ℝ)
    (ψ : Fin n → Fin n → State G → ℝ) (X : State G) :
    averageResidual K (rerootTest G r ψ) X =
      (∑ i : Fin n, ∑ j ∈ ball G r i, residual K (ψ i) j X) / n := by
  have hs (j : Fin n) :
      residual K (rerootTest G r ψ) j X = ∑ i ∈ ball G r j, residual K (ψ i) j X := by
    unfold residual rerootTest step
    rw [sum_sub_distrib]
    simp only [mul_sum]
    rw [sum_comm]
  unfold averageResidual
  simp only [Fintype.card_fin,hs]
  apply congrArg (· / (n:ℝ))
  unfold ball
  simp only [sum_filter]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  exact if_congr ⟨Close.symm,Close.symm⟩ rfl rfl

theorem tilted_ball_residual [Nonempty (Fin n)] {d r k : ℕ} {z M D : ℝ}
    (hz : 0 < z) (hd : DegreeLE G d) (hM : 0 ≤ M) (hD : 0 ≤ D)
    (ψ : Fin n → Fin n → State G → ℝ) (hloc : ∀ j, IsLocalTest G k (fun i => ψ i j))
    (hψ : ∀ i j X, |ψ i j X| ≤ M)
    (F : State G → ℝ) (hF : normSq (law G z) F = 1)
    (he : birthEnergy G (fun _ => z) F ≤ D) :
    let K := siteKernel G (fun _ => z)
    let M' := ((d+1)^r:ℕ)*M
    mean (law G z) (fun X => F X^2 *
      (((∑ i : Fin n, ∑ j ∈ ball G r i, residual K (ψ i) j X) / n)^2)) ≤
    8*M'^2*(D+1)/Real.sqrt n + 8*M'^2*((d+1)^(max (r+k) 1):ℕ)/n := by
  intro K M'
  have hs := tilted_local_test_residual G hz hd (rerootTest G r ψ)
    (rerootTest_local G hloc) F (show 0 ≤ M' from mul_nonneg (Nat.cast_nonneg _) hM) hD
    (rerootTest_bound G hd hM ψ hψ) hF he
  simpa only [reroot_residual] using hs

end
end Transition.Empirical

#print axioms Transition.Empirical.tilted_ball_residual
