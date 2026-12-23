import Transition.RelaxedAnchorMGF
namespace Transition.Relaxed
open Real Finset Equiv Equiv.Perm
noncomputable section
open Classical
variable {A : Type} [Fintype A] {f : Perm A → ℝ} {K : ℝ}

theorem partial_mgf (S : Finset A) (hf : LipSwaps K f) (hk : 2*K ≤ 1) :
    ∃ g : Perm A → ℝ, ConstSwaps S g ∧ LipSwaps K g ∧ (∑ e, g e) = (∑ e, f e) ∧
      (∑ e, exp (f e)) ≤ exp ((S.card:ℝ)*(2*K)^2) * ∑ e, exp (g e) := by
  induction S using Finset.induction_on with
  | empty => exact ⟨f,by simp [ConstSwaps],hf,rfl,by simp⟩
  | @insert z S hz ih =>
    obtain ⟨g,hg,hl,he,hm⟩ := ih
    have ht := mem_insert_self z S
    refine ⟨avgSwap (insert z S) z g,avgSwap_const hz hg,avg_lip ht hl,
      (avgSwap_sum ht g).trans he,hm.trans ?_⟩
    rw [card_insert_of_not_mem hz,Nat.cast_add,Nat.cast_one,add_mul,one_mul,
      exp_add,mul_assoc]
    exact mul_le_mul_of_nonneg_left (step_mgf ht hl hk) (exp_nonneg _)

theorem perm_mgf (hf : LipSwaps K f) (hk : 2*K ≤ 1) :
    (∑ e, exp (f e)) / Fintype.card (Perm A) ≤
      exp (Fintype.card A * (2*K)^2 + (∑ e, f e) / Fintype.card (Perm A)) := by
  obtain ⟨g,hg,_,he,hm⟩ := partial_mgf univ hf hk
  have hc : 0 < (Fintype.card (Perm A):ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hh : g = fun _ => g 1 := funext (const_full hg)
  rw [hh,sum_const,card_univ,nsmul_eq_mul] at he
  rw [hh,sum_const,card_univ,card_univ,nsmul_eq_mul] at hm
  rw [← he,mul_div_cancel_left₀ _ hc.ne',exp_add,div_le_iff₀ hc,mul_assoc,mul_comm (exp (g 1))]
  exact hm

theorem perm_mgf_two (hf : LipSwaps K f) (hk : 2*K ≤ 1) :
    ((∑ e, exp (f e)) / Fintype.card (Perm A)) *
    ((∑ e, exp (-f e)) / Fintype.card (Perm A)) ≤
      exp (2*Fintype.card A * (2*K)^2) := by
  have hh : LipSwaps K (fun e => -f e) := by
    intro e x y
    rw [neg_sub_neg,abs_sub_comm]
    exact hf _ _ _
  refine (mul_le_mul (perm_mgf hf hk) (perm_mgf hh hk) (by positivity) (by positivity)).trans_eq ?_
  rw [← exp_add,sum_neg_distrib]
  congr 1
  ring
end
end Transition.Relaxed
