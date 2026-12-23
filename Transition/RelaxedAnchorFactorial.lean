import Transition.RelaxedAnchorExact
namespace P8Hardcore.Pairing
open Finset
noncomputable section
open Classical
variable {A : Type} [Fintype A]

theorem odd_product_factorial (m : ℕ) :
    (∏ i ∈ range m, (2*i+1))*m.factorial*2^m = (2*m).factorial := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [show 2*(m+1) = 2*m+1+1 by omega,Nat.factorial_succ (2*m+1),
      Nat.factorial_succ (2*m), ← ih,prod_range_succ,Nat.factorial_succ m,pow_succ]
    ring

theorem pair_factorial (m : ℕ) (ha : Fintype.card A = 2*m) :
    Nat.card (Pairing A)*m.factorial*2^m = (2*m).factorial := by
  rw [card_pairing_even m ha,odd_product_factorial]

theorem avoiding_factorial (m k : ℕ) (S : Finset A) (ha : Fintype.card A = 2*m)
    (hk : k ≤ m) (hs : S.card = k) :
    Nat.card (Avoiders S)*(m-k).factorial*2^(m-k) = (2*m-k).factorial := by
  induction k generalizing A m with
  | zero =>
    let e : Avoiders S ≃ Pairing A :=
      ⟨Subtype.val,fun p => ⟨p,by simp [avoids,card_eq_zero.mp hs]⟩,fun _ => rfl,fun _ => rfl⟩
    rw [Nat.card_congr e,Nat.sub_zero,Nat.sub_zero]
    exact pair_factorial _ ha
  | succ k ih =>
    obtain _ | m := m
    · omega
    obtain ⟨x,hx⟩ := card_pos.mp (show 0 < S.card by omega)
    obtain ⟨y,hy⟩ := exists_mem_not_mem_of_card_lt_card
      (show S.card < (univ : Finset A).card by rw [card_univ,ha]; omega)
    have hxy : x ≠ y := fun h => hy.2 (h ▸ hx)
    have hc : Fintype.card (WithoutPair x y) = 2*m := by
      rw [card_withoutPair x y hxy,ha]
      omega
    have hr : (remSet S x y).card = k := by rw [remSet_card S hx hy.2,hs]; omega
    have hh := ih m (remSet S x y) hc (by omega) hr
    rw [avoid_card_exact S hx hy.2,ha,hs,Nat.succ_sub_succ_eq_sub,
      show 2*(m+1)-(k+1) = 2*m-k+1 by omega,Nat.factorial_succ (2*m-k),← hh]
    ring
end
end P8Hardcore.Pairing
