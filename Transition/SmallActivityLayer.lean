import Transition.Inputs
namespace Transition.Local
open P8Hardcore Finset Real
noncomputable section
open Classical
set_option maxHeartbeats 600000
variable {n k : ℕ}

def layer (n k : ℕ) := (univ : Finset (Fin n)).powersetCard k

theorem erase_count (F : Finset (Fin n) → ℝ) (k : ℕ) :
    (∑ B ∈ layer n (k+1), ∑ i ∈ B, F (B.erase i)) =
      ((n-k:ℕ):ℝ) * (∑ A ∈ layer n k, F A) := by
  have hi (i : Fin n) :
      (∑ B ∈ (layer n (k+1)).filter (fun B => i ∈ B), F (B.erase i)) =
        ∑ A ∈ (layer n k).filter (fun A => i ∉ A), F A := by
    apply sum_bij (fun B _ => B.erase i)
    · intro B hb
      obtain ⟨hl,hi⟩ := mem_filter.mp hb
      exact mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _,
        by rw [card_erase_of_mem hi,(mem_powersetCard.mp hl).2,Nat.add_sub_cancel]⟩,
        not_mem_erase i B⟩
    · intro B hb C hc he
      exact (insert_erase (mem_filter.mp hb).2).symm.trans
        ((congrArg (insert i) he).trans (insert_erase (mem_filter.mp hc).2))
    · intro A ha
      obtain ⟨hl,hi⟩ := mem_filter.mp ha
      exact ⟨insert i A,mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _,
        by rw [card_insert_of_not_mem hi,(mem_powersetCard.mp hl).2]⟩,mem_insert_self _ _⟩,
        erase_insert hi⟩
    · intros; rfl
  have hh := sum_congr (s₁:=univ) rfl fun i _ => hi i
  simp only [sum_filter] at hh
  conv_lhs at hh => rw [sum_comm]
  conv_rhs at hh => rw [sum_comm]
  all_goals
    have hL (B : Finset (Fin n)) :
        (∑ i, if i ∈ B then F (B.erase i) else 0) = ∑ i ∈ B, F (B.erase i) := by
      rw [← sum_filter]; simp
    have hR (A : Finset (Fin n)) (hA : A ∈ layer n k) :
        (∑ i, if i ∉ A then F A else 0) = ((n-k:ℕ):ℝ) * F A := by
      rw [← sum_filter,show univ.filter (fun i => i ∉ A) = univ \ A by ext i; simp,
        sum_const,nsmul_eq_mul,card_sdiff (subset_univ _),card_univ,
        Fintype.card_fin,(mem_powersetCard.mp hA).2]
    simp only [hL] at hh
    rw [sum_congr rfl hR,← mul_sum] at hh
    exact hh

def layerMean (F : Finset (Fin n) → ℝ) (k : ℕ) :=
  (∑ A ∈ layer n k, F A) / (layer n k).card

theorem layer_step (F : Finset (Fin n) → ℝ) {c : ℝ} (hk : k < n)
    (h : ∀ B : Finset (Fin n), B.card = k+1 →
      (B.card - c) * F B ≤ ∑ i ∈ B, F (B.erase i)) :
    ((k:ℝ)+1 - c) * layerMean F (k+1) ≤ ((k:ℝ)+1) * layerMean F k := by
  have hs := sum_le_sum (s:=layer n (k+1)) fun B hb => h B (mem_powersetCard.mp hb).2
  have hc := erase_count (n:=n) (fun _ => 1) k
  have he (B : Finset (Fin n)) (hb : B ∈ layer n (k+1)) : B.card = k+1 :=
    (mem_powersetCard.mp hb).2
  have eqB (B : Finset (Fin n)) (hb : B ∈ layer n (k+1)) :
      (B.card - c) * F B = ((k+1:ℕ)-c) * F B := by rw [he B hb]
  rw [sum_congr rfl eqB,
    ← mul_sum,erase_count] at hs
  simp only [sum_const,nsmul_eq_mul,mul_one] at hc
  rw [sum_congr rfl (fun B hb => congrArg (fun t : ℕ => (t:ℝ)) (he B hb)),sum_const,nsmul_eq_mul] at hc
  push_cast at hs hc
  have hp : 0 < ((layer n k).card:ℝ) := by
    rw [layer,card_powersetCard,card_univ,Fintype.card_fin]
    exact_mod_cast Nat.choose_pos hk.le
  have hp' : 0 < ((layer n (k+1)).card:ℝ) := by
    rw [layer,card_powersetCard,card_univ,Fintype.card_fin]
    exact_mod_cast Nat.choose_pos hk
  unfold layerMean
  rw [← mul_div_assoc,← mul_div_assoc,div_le_div_iff₀ hp' hp]
  refine (mul_le_mul_of_nonneg_right hs hp.le).trans_eq ?_
  rw [mul_right_comm ((n-k:ℕ):ℝ),← hc]
  ring
end
end Transition.Local
