import Transition.RelaxedAvoid
namespace P8Hardcore.Pairing
open Finset Real
noncomputable section
open Classical
variable {A : Type} [Fintype A] {M : ℝ}

theorem avoid_factor {r k : ℕ} (h : k+1 < r) (hm : (r:ℝ) ≤ M) :
    ((r-(k+1):ℕ):ℝ) ≤ ((r-1:ℕ):ℝ) * exp (-(k:ℝ)/M) := by
  have hr : 1 < (r:ℝ) := by exact_mod_cast (by omega : 1 < r)
  have hp : 0 < M := by linarith
  rw [Nat.cast_sub h.le,Nat.cast_sub (by omega : 1 ≤ r),Nat.cast_add,Nat.cast_one]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (add_one_le_exp _) (by linarith))
  rw [mul_add,mul_one,← mul_div_assoc]
  have h0 := mul_le_mul_of_nonneg_left (show (r:ℝ)-1 ≤ M by linarith)
    (Nat.cast_nonneg (α:=ℝ) k)
  have h1 : -(k:ℝ) ≤ ((r:ℝ)-1) * -(k:ℝ) / M := (le_div_iff₀ hp).mpr (by linarith)
  linarith

theorem avoid_estimate (hM : 0 < M) (k : ℕ) (S : Finset A)
    (hS : S.card = k) (hm : (Fintype.card A:ℝ) ≤ M) :
    (Nat.card (Avoiders S):ℝ) ≤ (Nat.card (Pairing A):ℝ) * exp (-((k:ℝ)*(k-1))/(2*M)) := by
  induction k generalizing A with
  | zero =>
    have h := Nat.card_le_card_of_injective (fun p : Avoiders S => p.val) Subtype.val_injective
    simpa using (show (Nat.card (Avoiders S):ℝ) ≤ (Nat.card (Pairing A):ℝ) from
      Nat.cast_le.mpr h)
  | succ k ih =>
    by_cases h : Nonempty (Avoiders S)
    · obtain ⟨p⟩ := h
      obtain ⟨x,hx⟩ := card_pos.mp (show 0 < S.card by omega)
      let y := p.val.val x
      have hy : y ∉ S := p.property x hx
      have hxy : x ≠ y := fun e => hy (e ▸ hx)
      have hl : k+1 < Fintype.card A := by
        have ht := card_le_univ (insert y S)
        rw [card_insert_of_not_mem hy,hS] at ht
        exact ht
      have h1 : (remSet S x y).card = k := by rw [remSet_card S hx hy,hS]; omega
      have h2 : (Fintype.card (WithoutPair x y):ℝ) ≤ M := by
        rw [card_withoutPair x y hxy]
        exact le_trans (Nat.cast_le.mpr (Nat.sub_le _ _)) hm
      have h3 := ih (remSet S x y) h1 h2
      have h4 := Nat.cast_le (α:=ℝ) |>.mpr (avoid_card S hx hy)
      rw [hS,Nat.cast_mul] at h4
      have he : Nat.card (Pairing A) =
          (Fintype.card A - 1) * Nat.card (Pairing (WithoutPair x y)) := by
        simpa only [Nat.card_eq_fintype_card] using card_pairing_delete_pair x y hxy
      refine h4.trans ((mul_le_mul (avoid_factor hl hm) h3
        (Nat.cast_nonneg _) (by positivity)).trans ?_)
      rw [he,Nat.cast_mul,Nat.cast_add,Nat.cast_one]
      have hh : -(((k:ℝ)+1)*(k+1-1))/(2*M) =
          -(k:ℝ)/M + -((k:ℝ)*(k-1))/(2*M) := by field_simp; ring
      rw [hh,exp_add]
      exact le_of_eq (by ring)
    · have he := not_nonempty_iff.mp h
      rw [Nat.card_of_isEmpty,Nat.cast_zero]
      positivity
end
end P8Hardcore.Pairing
