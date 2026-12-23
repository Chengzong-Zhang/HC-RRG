import Transition.UnboundedActivity
import Transition.RelaxedPartition

namespace Transition.Relaxed
noncomputable section
open Classical Finset P8Hardcore Real

def lowInterior {V : Type*} [DecidableEq V] {G : SimpleGraph V} (S : State G)
    (j k : ℕ) (X : State G) :=
  (X.val \ S.val).card ≤ j ∧ (X.val ∩ S.val).card ≤ k

private def subsetsUpTo {V : Type*} (T : Finset V) (k : ℕ) :=
  (range (k+1)).biUnion (fun i => T.powersetCard i)

private theorem mem_subsetsUpTo {V : Type*} {A T : Finset V} {k : ℕ}
    (hA : A ⊆ T) (hk : A.card ≤ k) : A ∈ subsetsUpTo T k := by
  exact mem_biUnion.mpr ⟨A.card,mem_range.mpr (Nat.lt_succ_of_le hk),
    mem_powersetCard.mpr ⟨hA,rfl⟩⟩

private theorem subsetsUpTo_card {V : Type*} (T : Finset V) (k : ℕ) :
    (subsetsUpTo T k).card ≤ ∑ i ∈ range (k+1), T.card.choose i := by
  unfold subsetsUpTo
  exact (card_biUnion_le).trans_eq (sum_congr rfl fun _ _ => card_powersetCard _ _)

private theorem lowInterior_card {n : ℕ} (G : Graph n) (S : State G) (j k : ℕ) :
    (univ.filter (lowInterior S j k)).card ≤
      (∑ a ∈ range (j+1), n.choose a) * (∑ b ∈ range (k+1), S.val.card.choose b) := by
  let A := subsetsUpTo (univ : Finset (Fin n)) j
  let B := subsetsUpTo S.val k
  have hi : (univ.filter (lowInterior S j k)).card ≤ (A ×ˢ B).card := by
    apply card_le_card_of_injOn (fun X : State G => (X.val \ S.val,X.val ∩ S.val))
    · intro X hX
      obtain ⟨hj,hk⟩ := (mem_filter.mp hX).2
      change (X.val \ S.val,X.val ∩ S.val) ∈ A ×ˢ B
      exact mem_product.mpr ⟨mem_subsetsUpTo (subset_univ _) hj,
        mem_subsetsUpTo inter_subset_right hk⟩
    · intro X _ Y _ he
      apply Subtype.ext
      calc
        X.val = (X.val \ S.val) ∪ (X.val ∩ S.val) := by
          ext v; by_cases h : v ∈ S.val <;> simp [h]
        _ = (Y.val \ S.val) ∪ (Y.val ∩ S.val) := by
          have h₁ : X.val \ S.val = Y.val \ S.val := congrArg Prod.fst he
          have h₂ : X.val ∩ S.val = Y.val ∩ S.val := congrArg Prod.snd he
          rw [h₁,h₂]
        _ = Y.val := by
          ext v; by_cases h : v ∈ S.val <;> simp [h]
  rw [card_product] at hi
  have ha := subsetsUpTo_card (univ : Finset (Fin n)) j
  rw [card_univ,Fintype.card_fin] at ha
  exact hi.trans (Nat.mul_le_mul ha (subsetsUpTo_card S.val k))

private theorem log_two_le_seven_tenths : Real.log 2 ≤ 0.7 := by
  apply (log_le_iff_le_exp (by norm_num : (0:ℝ)<2)).mpr
  have h := Real.sum_le_exp_of_nonneg (by norm_num : (0:ℝ) ≤ 0.7) 4
  norm_num [Finset.sum_range_succ, Nat.factorial] at h
  linarith

private theorem log_three_fourths_le : Real.log (3/4) ≤ -0.285 := by
  have h := Real.exp_bound' (by norm_num : (0:ℝ) ≤ 0.285)
    (by norm_num : (0.285:ℝ) ≤ 1) (n:=6) (by decide)
  norm_num [Finset.sum_range_succ,Nat.factorial] at h
  have h' : exp 0.285 ≤ (4:ℝ)/3 := by linarith
  have he := Real.log_le_log (exp_pos _) h'
  rw [log_exp,show (4:ℝ)/3 = (3/4)⁻¹ by norm_num,log_inv] at he
  linarith

theorem lowInterior_normalized_weight {n d : ℕ} (G : Graph n) (S : State G)
    (hd : 0 < d) (hL : 100000000 ≤ L d) {j k : ℕ} {z : ℝ}
    (hz : 1 ≤ z) (hj : (j:ℝ) ≤ 0.01*N n d) (hk : (k:ℝ) ≤ S.val.card/4+0.005*N n d)
    (hm : 1.98*L d*N n d ≤ (S.val.card:ℝ)) :
    (∑ X with lowInterior S j k X, z^X.val.card * ((1+z)⁻¹)^S.val.card) ≤
      exp (-0.2*(N n d*L d)) := by
  let m := S.val.card
  have hN : 0 ≤ N n d := by unfold N; positivity
  have hL' : 0 ≤ L d := by linarith
  have hd' : (1:ℝ) ≤ d := by exact_mod_cast hd
  have hmc : 0 ≤ (m:ℝ) := Nat.cast_nonneg _
  have ht : 2*((j:ℝ)+k) ≤ m := by
    have hh := mul_le_mul_of_nonneg_right (show (1:ℝ) ≤ L d by linarith) hN
    dsimp [m]
    linarith only [hm,hh,hj,hk,hN]
  have hjn : j ≤ n := Nat.cast_le.mp (hj.trans ((mul_le_of_le_one_left hN (by norm_num)).trans
    (div_le_self (Nat.cast_nonneg _) hd')))
  have hkm : k ≤ m := (Nat.cast_le (α:=ℝ)).mp (by linarith only [ht,Nat.cast_nonneg (α:=ℝ) j,Nat.cast_nonneg (α:=ℝ) k])
  refine (low_total_weight_antitone G S _ le_rfl hz (fun X hX => ?_)).trans ?_
  · obtain ⟨he,hi⟩ := (mem_filter.mp hX).2
    have heq : (X.val \ S.val).card + (X.val ∩ S.val).card = X.val.card :=
      card_sdiff_add_card_inter _ _
    apply Nat.cast_le (α:=ℝ) |>.mp
    rw [← heq,Nat.cast_mul,Nat.cast_add,Nat.cast_ofNat]
    have he' : ((X.val \ S.val).card:ℝ) ≤ j := Nat.cast_le.mpr he
    have hi' : ((X.val ∩ S.val).card:ℝ) ≤ k := Nat.cast_le.mpr hi
    exact (mul_le_mul_of_nonneg_left (add_le_add he' hi') (by norm_num)).trans ht
  simp only [one_pow,one_mul,show (1:ℝ)+1=2 by norm_num,sum_const,nsmul_eq_mul]
  have hh := lowInterior_card G S j k
  have hh' : ((univ.filter (lowInterior S j k)).card:ℝ) ≤
      (∑ a ∈ range (j+1), (n.choose a:ℝ)) * (∑ b ∈ range (k+1), (m.choose b:ℝ)) := by
    exact_mod_cast hh
  refine (mul_le_mul_of_nonneg_right hh' (by positivity)).trans ?_
  have houter : (∑ a ∈ range (j+1), (n.choose a:ℝ)) ≤ exp (j*L d+N n d) := by
    simpa using truncated_exp (m:=0) hjn hd (z:=1) (by norm_num)
  have hinner : (∑ a ∈ range (k+1), (m.choose a:ℝ)) * ((2:ℝ)⁻¹)^m ≤
      exp (k*Real.log 2+m*Real.log (3/4)) := by
    have hp := truncated_binomial hkm (d:=2) (z:=1) (by norm_num) (by norm_num)
    simp only [one_pow,mul_one] at hp
    refine (mul_le_mul_of_nonneg_right hp (by positivity)).trans_eq ?_
    rw [exp_add,exp_nat_mul,exp_nat_mul,exp_log (by norm_num),exp_log (by norm_num),
      mul_assoc,← mul_pow]
    norm_num
  rw [mul_assoc]
  refine (mul_le_mul houter hinner (by positivity) (exp_nonneg _)).trans ?_
  rw [← exp_add,exp_le_exp]
  have h₁ := mul_le_mul_of_nonneg_left log_two_le_seven_tenths (Nat.cast_nonneg (α:=ℝ) k)
  have h₂ := mul_le_mul_of_nonneg_left log_three_fourths_le hmc
  have h₃ := mul_le_mul_of_nonneg_right hj hL'
  have h₄ := mul_le_mul_of_nonneg_right hL hN
  dsimp [m] at hmc h₂ ⊢
  linarith only [h₁,h₂,h₃,h₄,hk,hm]

end
end Transition.Relaxed

#print axioms Transition.Relaxed.lowInterior_normalized_weight
