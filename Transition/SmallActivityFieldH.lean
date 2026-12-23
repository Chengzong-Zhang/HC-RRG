import Transition.SmallActivityLemma91
namespace Transition.Local
open P8Hardcore Finset Real
noncomputable section
open Classical
set_option maxHeartbeats 700000
variable {V : Type} [Fintype V] (G : SimpleGraph V) (u : V → ℝ) (g : Field G)

def weightedField (i : V) (X : State G) := √(u i) * g i X

def diffTerm (i j : V) (X : State G) :=
  if i ≠ j ∧ ¬ G.Adj i j then u i * u j * (birthGradient G (g i) j X)^2 else 0

def H := ∑ i, ∑ j, mean (hardCore G u) (diffTerm G u g i j)

omit [Fintype V] in
theorem diff_nonneg (hu : ∀ i, 0 < u i) (i j : V) (X) :
    0 ≤ diffTerm G u g i j X := by
  unfold diffTerm
  split
  · exact mul_nonneg (mul_nonneg (hu i).le (hu j).le) (sq_nonneg _)
  · rfl

theorem H_nonneg (hu : ∀ i, 0 < u i) : 0 ≤ H G u g :=
  sum_nonneg fun i _ => sum_nonneg fun j _ => sum_nonneg fun X _ =>
    mul_nonneg (hardCore_pos G u hu X).le (diff_nonneg G u g hu i j X)

omit [Fintype V] in
theorem neighbor_difference_of_ceiling {B : ℝ} (hu : ∀ i, 0 < u i) (hx : ∀ i, u i ≤ B)
    (hg : Legal G g) (i j : V) (X : State G) :
    u j * (birthGradient G (weightedField G u g i) j X)^2 ≤ diffTerm G u g i j X +
      (if i = j ∨ G.Adj i j then B * (u i * (g i X)^2) else 0) := by
  have ht := mul_nonneg (hu i).le (sq_nonneg (g i X))
  by_cases h : i = j ∨ G.Adj i j
  · rw [if_pos h]
    refine le_add_of_nonneg_of_le (diff_nonneg G u g hu i j X) ?_
    unfold birthGradient
    by_cases hj : Available G X j
    · have hn : ¬ Available G (insertState G X j hj) i := by
        intro h'
        have hi := (available_insert_iff G X j i hj).mp h'
        exact h.elim hi.1 hi.2.1
      simp only [dif_pos hj,weightedField,hg _ _ hn,mul_zero,zero_sub,neg_sq,mul_pow,
        Real.sq_sqrt (hu i).le]
      exact mul_le_mul_of_nonneg_right (hx j) ht
    · rw [dif_neg hj,zero_pow (by decide : 2 ≠ 0),mul_zero]
      exact mul_nonneg ((hu j).le.trans (hx j)) ht
  · rw [if_neg h,add_zero,diffTerm,if_pos (not_or.mp h)]
    unfold birthGradient
    split
    · simp only [weightedField,← mul_sub,mul_pow,Real.sq_sqrt (hu i).le]
      exact le_of_eq (by ring)
    · simp

omit [Fintype V] in
theorem neighbor_difference (hu : ∀ i, 0 < u i) (hx : ∀ i, u i ≤ 1.05)
    (hg : Legal G g) (i j : V) (X : State G) :
    u j * (birthGradient G (weightedField G u g i) j X)^2 ≤ diffTerm G u g i j X +
      (if i = j ∨ G.Adj i j then 1.05 * (u i * (g i X)^2) else 0) :=
  neighbor_difference_of_ceiling G u g hu hx hg i j X

theorem field_charge_of_ceiling {d : ℕ} (hd : DegreeLE G d) (hu : ∀ i, 0 < u i)
    {B : ℝ} (hB : 0 ≤ B) (hx : ∀ i, u i ≤ B) (hg : Legal G g) :
    (∑ i, birthEnergy G u (weightedField G u g i)) ≤
      H G u g + B*((d:ℝ)+1) * E G u g := by
  unfold E H
  rw [mul_sum,← sum_add_distrib]
  refine sum_le_sum fun i _ => ?_
  rw [← E_gradient]
  let A := univ.filter (fun j => i = j ∨ G.Adj i j)
  let M := ∑ X, hardCore G u X * (u i * (g i X)^2)
  have hm : 0 ≤ M := sum_nonneg fun X _ =>
    mul_nonneg (hardCore_pos G u hu X).le (mul_nonneg (hu i).le (sq_nonneg _))
  have hc : A.card ≤ d+1 := by
    have hs : A ⊆ insert i (univ.filter (G.Adj i)) := by
      intro j hj
      rcases (mem_filter.mp hj).2 with e|e
      · exact mem_insert.mpr (.inl e.symm)
      · exact mem_insert.mpr (.inr (mem_filter.mpr ⟨mem_univ _,e⟩))
    have he : ((univ.filter (G.Adj i) : Finset V) : Set V) = G.neighborSet i := by ext; simp
    have hd' := hd i
    rw [← he,Set.ncard_coe_Finset] at hd'
    exact (card_le_card hs).trans ((card_insert_le _ _).trans (Nat.add_le_add_right hd' _))
  have hs : (∑ j, if i = j ∨ G.Adj i j then B*M else 0) ≤ B*((d:ℝ)+1)*M := by
    rw [← sum_filter,sum_const,nsmul_eq_mul,mul_left_comm,mul_assoc B ((d:ℝ)+1)]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (show (A.card:ℝ) ≤ (d:ℝ)+1 by exact_mod_cast hc) hm) hB
  refine le_trans ?_ (add_le_add le_rfl hs)
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro j _
  have he := sum_le_sum (s:=univ) fun X _ => mul_le_mul_of_nonneg_left
    (neighbor_difference_of_ceiling G u g hu hx hg i j X) (hardCore_pos G u hu X).le
  refine he.trans_eq ?_
  simp only [mul_add,sum_add_distrib,mul_ite,mul_zero,← sum_ite_irrel,sum_const_zero,
    mul_left_comm (hardCore G u _) B,← mul_sum,mean,M]
  by_cases h : i = j ∨ G.Adj i j <;> simp [h,mul_sum]

theorem field_charge {d : ℕ} (hd : DegreeLE G d) (hu : ∀ i, 0 < u i)
    (hx : ∀ i, u i ≤ 1.05) (hg : Legal G g) :
    (∑ i, birthEnergy G u (weightedField G u g i)) ≤
      H G u g + 1.05*((d:ℝ)+1) * E G u g :=
  field_charge_of_ceiling G u g hd hu (by norm_num) hx hg

end
end Transition.Local
#print axioms Transition.Local.field_charge
