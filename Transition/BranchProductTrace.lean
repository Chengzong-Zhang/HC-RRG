import P8Hardcore.BinomialMode
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real

namespace Transition.BranchTrace
open Classical Finset P8Hardcore Real
noncomputable section

variable {J E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Weighted Cauchy–Schwarz for the vector coefficients of an orthogonal
decomposition. Components with zero form cost are absent. -/
theorem weighted_projection (s : Finset J) (v : J → E) (a w : J → ℝ)
    (hw : ∀ i ∈ s, 0 ≤ w i) (hz : ∀ i ∈ s, w i = 0 → v i = 0) :
    ‖∑ i ∈ s, a i • v i‖^2 ≤
      (∑ i ∈ s, (a i)^2/w i)*(∑ i ∈ s, w i*‖v i‖^2) := by
  let f i := |a i| / sqrt (w i)
  let g i := sqrt (w i) * ‖v i‖
  have hfg (i) (hi : i ∈ s) : ‖a i • v i‖ = f i*g i := by
    rw [norm_smul,Real.norm_eq_abs]
    by_cases he : w i = 0
    · simp [he,hz i hi he,f,g]
    · have hp : sqrt (w i) ≠ 0 := (sqrt_pos.mpr (lt_of_le_of_ne (hw i hi) (Ne.symm he))).ne'
      dsimp [f,g]
      field_simp [hp] <;> ring
  have hf (i) (hi : i ∈ s) : (f i)^2 = (a i)^2/w i := by
    simp only [f,div_pow,sq_abs,sq_sqrt (hw i hi)]
  have hg (i) (hi : i ∈ s) : (g i)^2 = w i*‖v i‖^2 := by
    simp only [g,mul_pow,sq_sqrt (hw i hi)]
  have hn := norm_sum_le s (fun i => a i • v i)
  have hh := (pow_le_pow_left₀ (norm_nonneg _) hn 2).trans
    (by simpa only [sum_congr rfl hfg] using sum_mul_sq_le_sq_mul_sq s f g)
  exact hh.trans_eq (by rw [sum_congr rfl hf,sum_congr rfl hg])

def coordinateCost (k : ℕ) (α γ : ℝ) {m : ℕ} (S : Finset (Fin m)) :=
  (k:ℝ)*γ + α*S.card

def vacancyCoefficient (q : ℝ) {m : ℕ} (S : Finset (Fin m)) :=
  sqrt (q^S.card*(1-q)^(m-S.card))

theorem reciprocal_coefficient (m k : ℕ) {q : ℝ} (hq : 0 ≤ q) (hq' : q ≤ 1) (α γ : ℝ) :
    (∑ S : Finset (Fin m), (vacancyCoefficient q S)^2/coordinateCost k α γ S) =
      ∑ j ∈ range (m+1), binomialMass m q j/((k:ℝ)*γ+α*j) := by
  let f (j : ℕ) := q^j*(1-q)^(m-j)/((k:ℝ)*γ+α*j)
  have hf : ∀ S : Finset (Fin m),
      (vacancyCoefficient q S)^2/coordinateCost k α γ S = f S.card := by
    intro S
    rw [vacancyCoefficient,sq_sqrt (mul_nonneg (pow_nonneg hq _) (pow_nonneg (sub_nonneg.mpr hq') _))]
    rfl
  simp only [hf]
  have hmap (S : Finset (Fin m)) (_ : S ∈ (univ : Finset (Finset (Fin m)))) :
      S.card ∈ range (m+1) := mem_range.mpr (Nat.lt_succ_of_le (by simpa using card_le_univ S))
  rw [← sum_fiberwise_of_maps_to hmap (fun S => f S.card)]
  apply sum_congr rfl
  intro j _
  have he : (univ.filter (fun S : Finset (Fin m) => S.card = j)) = powersetCard j univ := by
    ext S
    simp
  rw [he,sum_congr rfl (fun S hS => congrArg f (mem_powersetCard.mp hS).2),sum_const,
    nsmul_eq_mul,card_powersetCard,card_univ,Fintype.card_fin]
  unfold f binomialMass
  ring

/-- The vacancy projection in the sector with `k` orthogonal-complement
coordinates has the reciprocal binomial constant of the paper. -/
theorem reciprocal_product_bound (m k : ℕ) {q : ℝ} (hq : 0 ≤ q) (hq' : q ≤ 1)
    {α γ : ℝ} (hα : 0 < α) (hγ : 0 < γ) (v : Finset (Fin m) → E)
    (hmean : k = 0 → v ∅ = 0) :
    ‖∑ S : Finset (Fin m), vacancyCoefficient q S • v S‖^2 ≤
      (∑ j ∈ range (m+1), binomialMass m q j/((k:ℝ)*γ+α*j))*
        (∑ S : Finset (Fin m), coordinateCost k α γ S * ‖v S‖^2) := by
  have h0 (S : Finset (Fin m)) : 0 ≤ coordinateCost k α γ S := by
    unfold coordinateCost
    positivity
  have hz (S : Finset (Fin m)) (h : coordinateCost k α γ S = 0) : v S = 0 := by
    have hk : k = 0 := by
      by_contra hn
      exact (ne_of_gt (add_pos_of_pos_of_nonneg
        (mul_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)) hγ) (by positivity) :
        0 < coordinateCost k α γ S)) h
    have hS : S.card = 0 := by
      unfold coordinateCost at h
      rw [hk,Nat.cast_zero,zero_mul,zero_add,mul_eq_zero] at h
      exact Nat.cast_eq_zero.mp (h.resolve_left hα.ne')
    rw [card_eq_zero.mp hS]
    exact hmean hk
  have hh := weighted_projection univ v (vacancyCoefficient q) (coordinateCost k α γ)
    (fun S _ => h0 S) (fun S _ => hz S)
  rw [reciprocal_coefficient m k hq hq' α γ] at hh
  exact hh

end
end Transition.BranchTrace

#print axioms Transition.BranchTrace.reciprocal_product_bound
