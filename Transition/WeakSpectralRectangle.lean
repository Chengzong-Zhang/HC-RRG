import Transition.WeakSpectralCuts

namespace Transition.WeakSpectral
open Classical Finset Real
noncomputable section

variable {V : Type} [Fintype V]

def RectangleBound (A : V → V → ℝ) (α : ℝ) :=
  ∀ S T : Finset V, |∑ i ∈ S, ∑ j ∈ T, A i j| ≤ α*sqrt ((S.card:ℝ)*T.card)

private theorem linear_abs_box (S : Finset V) (x w : V → ℝ) {M C : ℝ}
    (hM : 0 ≤ M) (hx : ∀ i ∈ S, |x i| ≤ M)
    (h : ∀ T ⊆ S, |∑ i ∈ T, w i| ≤ C) :
    |∑ i ∈ S, x i*w i| ≤ 2*M*C := by
  have hp (x' : V → ℝ) (hx' : ∀ i ∈ S, 0 ≤ x' i ∧ x' i ≤ M) :
      |∑ i ∈ S, x' i*w i| ≤ M*C := by
    apply abs_le.mpr
    refine ⟨cut_linear S x' w hx' hM (fun T hT => (abs_le.mp (h T hT)).1),?_⟩
    have hh := cut_linear S x' (fun i => -w i) hx' hM (fun T hT => by
      rw [sum_neg_distrib]; linarith only [(abs_le.mp (h T hT)).2])
    simp only [mul_neg,sum_neg_distrib] at hh
    linarith only [hh]
  let l (i : V) := max (x i) 0
  let r (i : V) := max (-x i) 0
  have hl := hp l (fun i hi => ⟨le_max_right _ _,max_le (le_abs_self _ |>.trans (hx i hi)) hM⟩)
  have hr := hp r (fun i hi =>
    ⟨le_max_right _ _,max_le (neg_le_abs _ |>.trans (hx i hi)) hM⟩)
  have he : (∑ i ∈ S, x i*w i) = (∑ i ∈ S, l i*w i) - ∑ i ∈ S, r i*w i := by
    rw [← sum_sub_distrib]
    apply sum_congr rfl
    intro i _
    unfold l r
    rcases le_total (x i) 0 with hi|hi
    · rw [max_eq_right hi,max_eq_left (neg_nonneg.mpr hi)]
      ring
    · rw [max_eq_left hi,max_eq_right (neg_nonpos.mpr hi)]
      ring
  rw [he]
  exact (abs_sub _ _).trans (by linarith only [hl,hr])

theorem weighted_rectangle {A : V → V → ℝ} {α : ℝ}
    (hα : 0 ≤ α) (h : RectangleBound A α) (S T : Finset V)
    (x y : V → ℝ) {M N : ℝ} (hM : 0 ≤ M) (hN : 0 ≤ N)
    (hx : ∀ i ∈ S, |x i| ≤ M) (hy : ∀ j ∈ T, |y j| ≤ N) :
    |∑ i ∈ S, ∑ j ∈ T, x i*A i j*y j| ≤
      4*M*N*α*sqrt ((S.card:ℝ)*T.card) := by
  let C := α*sqrt ((S.card:ℝ)*T.card)
  have hc (I J : Finset V) (hi : I ⊆ S) (hj : J ⊆ T) :
      |∑ i ∈ I, ∑ j ∈ J, A i j| ≤ C :=
    (h I J).trans (mul_le_mul_of_nonneg_left (sqrt_le_sqrt
      (mul_le_mul (Nat.cast_le.mpr (card_le_card hi)) (Nat.cast_le.mpr (card_le_card hj))
        (Nat.cast_nonneg _) (Nat.cast_nonneg _))) hα)
  have hb (I : Finset V) (hi : I ⊆ S) :
      |∑ i ∈ I, ∑ j ∈ T, y j*A i j| ≤ 2*N*C := by
    rw [sum_comm]
    simp_rw [← mul_sum]
    exact linear_abs_box T y _ hN hy (fun J hj => by rw [sum_comm]; exact hc I J hi hj)
  have hw := linear_abs_box S x (fun i => ∑ j ∈ T, y j*A i j) hM hx hb
  rw [show (∑ i ∈ S, ∑ j ∈ T, x i*A i j*y j) =
      ∑ i ∈ S, x i*(∑ j ∈ T, y j*A i j) by
    simp_rw [mul_sum]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring]
  exact hw.trans_eq (by unfold C; ring)

theorem dyadic_level (x : ℝ) (hx : x ≠ 0) :
    ∃ k : ℤ, (2:ℝ)^k ≤ |x| ∧ |x| < (2:ℝ)^(k+1) := by
  exact exists_mem_Ico_zpow (abs_pos.mpr hx) (by norm_num)

end
end Transition.WeakSpectral

#print axioms Transition.WeakSpectral.weighted_rectangle
