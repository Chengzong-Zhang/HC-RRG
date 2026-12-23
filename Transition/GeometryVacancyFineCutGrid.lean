import Transition.GeometryCritical
namespace Transition.Field.Fine.Cut
noncomputable section
open Real P8Hardcore Finset Classical Filter
variable {n d : ℕ} {G : Graph n} {S T : Finset (Fin n)}
variable {A B C M m τ η : ℝ} {x y w : Fin n → ℝ}


def Grid (d k n : ℕ) (G : Graph n) :=
  ∀ j : ℕ, j ≤ k → CriticalCut 1000 ((j:ℝ)+1)⁻¹ d G

theorem grid_whp (hd : 0 < d) (hL : 1 ≤ L d) (k : ℕ) :
    WithHighProbabilityDegree d (Grid d k) := by
  have h (j : ℕ) := critical_cut_whp hL hd
    (by positivity : 0 < ((j:ℝ)+1)⁻¹) (inv_le_one_of_one_le₀ (by simp))
  induction k with
  | zero =>
    refine whp_pair (h 0) (h 0) ?_
    intro _ _ _ h₀ _ j hj
    rwa [Nat.eq_zero_of_le_zero hj]
  | succ k ih =>
    refine whp_pair ih (h (k+1)) ?_
    intro _ _ _ h₀ h₁ j hj
    rcases hj.eq_or_lt with h'|h'
    · rwa [h']
    exact h₀ j (Nat.le_of_lt_succ h')

theorem pick (hd : 0 < d) {q k : ℝ} (hq : 0 ≤ q) (hk : 0 ≤ k) (hb : q ≤ d*k) :
    ∃ j : ℕ, j ≤ d ∧
      ((j:ℝ)+1)⁻¹*q+1000*((j:ℝ)+1)*k ≤ 1001*(√q*√k+k) := by
  rcases hk.eq_or_lt with h|h
  · rw [← h,mul_zero] at hb
    exact ⟨0,Nat.zero_le _,by rw [← h,hq.antisymm hb |>.symm]; norm_num⟩
  let j := ⌊√q/√k⌋₊
  have hs := sqrt_nonneg q
  have ht := sqrt_pos.mpr h
  have h₀ : (j:ℝ) ≤ √q/√k := Nat.floor_le (by positivity)
  have h₁ := (le_div_iff₀ ht).mp h₀
  have h₂ : √q/√k < (j:ℝ)+1 := Nat.lt_floor_add_one _
  have h₃ := (div_lt_iff₀ ht).mp h₂
  have h₄ : √q ≤ d*√k := by
    have hd' : 1 ≤ (d:ℝ) := by exact_mod_cast hd
    have h' := sqrt_le_sqrt (hb.trans (mul_le_mul_of_nonneg_right
      (le_self_pow₀ hd' (by decide : (2:ℕ) ≠ 0)) hk))
    rwa [sqrt_mul (sq_nonneg _),sqrt_sq (Nat.cast_nonneg _)] at h'
  have h₅ : j ≤ d := Nat.cast_le (α:=ℝ) |>.mp (le_of_mul_le_mul_right (h₁.trans h₄) ht)
  have h₆ : ((j:ℝ)+1)⁻¹*q ≤ √q*√k := by
    rw [inv_mul_le_iff₀ (by positivity)]
    have h' := mul_le_mul_of_nonneg_left h₃.le hs
    rw [← sq,sq_sqrt hq] at h'
    exact h'.trans_eq (by ring)
  have h₇ := mul_le_mul_of_nonneg_right h₁ ht.le
  rw [mul_assoc,← sq,sq_sqrt hk] at h₇
  exact ⟨j,h₅,by linarith only [h₆,h₇,hk]⟩

end
end Transition.Field.Fine.Cut
#print axioms Transition.Field.Fine.Cut.pick
