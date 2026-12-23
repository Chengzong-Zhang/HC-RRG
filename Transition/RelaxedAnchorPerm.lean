import Transition.PairingRelabel
namespace Transition.Relaxed
open Finset Equiv Equiv.Perm
noncomputable section
open Classical
variable {A : Type} [Fintype A] {S : Finset A} {z x y : A} {f : Perm A → ℝ}

def ConstSwaps (S : Finset A) (f : Perm A → ℝ) : Prop :=
  ∀ (e : Perm A), ∀ x ∈ S, ∀ y ∈ S, f (e * swap x y) = f e

def avgSwap (S : Finset A) (z : A) (f : Perm A → ℝ) (e : Perm A) :=
  (∑ y ∈ S, f (e * swap z y)) / S.card

theorem swap_mem_of_mem (hx : x ∈ S) (hy : y ∈ S) (hz : z ∈ S) : swap x y z ∈ S := by
  by_cases h : z = x
  · simpa [h]
  by_cases h' : z = y
  · simpa [h']
  rwa [swap_apply_of_ne_of_ne h h']

theorem avgSwap_one (hz : z ∉ S) (hf : ConstSwaps S f) (e : Perm A) (x : A)
    (hx : x ∈ insert z S) :
    avgSwap (insert z S) z f (e * swap z x) = avgSwap (insert z S) z f e := by
  unfold avgSwap
  congr 1
  have ht := mem_insert_self z S
  refine sum_bij (fun y _ => swap z x y) (fun y hy => swap_mem_of_mem ht hx hy)
    (fun _ _ _ _ h => (swap z x).injective h) (fun y hy =>
      ⟨swap z x y,swap_mem_of_mem ht hx hy,by simp⟩) ?_
  intro y hy
  dsimp only
  rcases mem_insert.mp hx with rfl|hx
  · simp
  rcases mem_insert.mp hy with rfl|hy
  · simp
  by_cases hxy : x = y
  · subst y
    simp [mul_swap_mul_self]
  have hxz : x ≠ z := by rintro rfl; contradiction
  have hyz : y ≠ z := by rintro rfl; contradiction
  rw [swap_apply_of_ne_of_ne hyz (Ne.symm hxy),mul_assoc,swap_mul_eq_mul_swap,
    swap_inv,swap_apply_left,swap_apply_of_ne_of_ne hxz hxy,← mul_assoc,hf _ y hy x hx]

theorem avgSwap_const (hz : z ∉ S) (hf : ConstSwaps S f) :
    ConstSwaps (insert z S) (avgSwap (insert z S) z f) := by
  intro e x hx y hy
  by_cases h : x = y
  · simp [h]
  by_cases hxz : x = z
  · subst x; exact avgSwap_one hz hf e _ hy
  by_cases hyz : y = z
  · subst y; rw [swap_comm]; exact avgSwap_one hz hf e _ hx
  rw [← swap_mul_swap_mul_swap hyz (Ne.symm h),← mul_assoc,← mul_assoc,swap_comm y z,
    avgSwap_one hz hf _ x hx,avgSwap_one hz hf _ y hy,avgSwap_one hz hf _ x hx]

theorem avgSwap_sum (hz : z ∈ S) (f : Perm A → ℝ) :
    ∑ e, avgSwap S z f e = ∑ e, f e := by
  have hp : 0 < (S.card:ℝ) := Nat.cast_pos.mpr (card_pos.mpr ⟨z,hz⟩)
  unfold avgSwap
  rw [← sum_div,sum_comm]
  have he (y : A) : (∑ e : Perm A, f (e * swap z y)) = ∑ e, f e :=
    Equiv.sum_comp (Equiv.mulRight (swap z y)) f
  simp_rw [he]
  rw [sum_const,nsmul_eq_mul,mul_div_cancel_left₀ _ hp.ne']

theorem const_full (hf : ConstSwaps univ f) (e : Perm A) : f e = f 1 := by
  induction e using Equiv.Perm.swap_induction_on' with
  | one => rfl
  | mul_swap e x y _ ih => exact (hf _ _ (mem_univ x) _ (mem_univ y)).trans ih

end
end Transition.Relaxed
