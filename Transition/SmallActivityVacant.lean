import Transition.SmallActivityMarginal
namespace Transition.Local
open P8Hardcore Finset
noncomputable section
open Classical
set_option maxHeartbeats 650000
variable {V : Type} [Fintype V] (G : SimpleGraph V) (u : V → ℝ)

def vacant (A : Finset V) (X : State G) : ℝ := if Disjoint X.val A then 1 else 0

theorem vac_step (hu : ∀ k, 0 ≤ u k) (hx : ∀ k, u k ≤ 2) (A : Finset V) (i : V) :
    raw G u (vacant G A) ≤ 3 * raw G u (vacant G (insert i A)) := by
  rw [raw_site G u i,raw_site G u i]
  unfold baseSum
  rw [mul_sum]
  refine sum_le_sum fun X hh => ?_
  have hi := (mem_filter.mp hh).2
  have h0 : 0 ≤ weight G u X := prod_nonneg fun k _ => hu k
  have he : vacant G (insert i A) X = vacant G A X := by
    simp [vacant,disjoint_insert_right,hi]
  rw [mul_left_comm (3:ℝ)]
  apply mul_le_mul_of_nonneg_left _ h0
  by_cases ha : Available G X i
  · have hv : vacant G (insert i A) (insertState G X i ha) = 0 := by
      simp [vacant,insertState,disjoint_insert_right]
    have hm : vacant G A (insertState G X i ha) ≤ vacant G A X := by
      simp only [vacant,insertState,disjoint_insert_left]
      by_cases h : Disjoint X.val A <;> simp [h]
      split <;> norm_num
    have hp : 0 ≤ vacant G A X := by unfold vacant; split <;> norm_num
    simp only [dif_pos ha,he,hv,mul_zero,add_zero]
    linarith only [mul_le_mul_of_nonneg_left hm (hu i),mul_le_mul_of_nonneg_right (hx i) hp]
  · simp only [dif_neg ha,he,add_zero]
    unfold vacant
    split <;> norm_num

theorem vacancy_bound (hu : ∀ k, 0 ≤ u k) (hx : ∀ k, u k ≤ 2) (A : Finset V) :
    partition G u ≤ 3^A.card * raw G u (vacant G A) := by
  induction A using Finset.induction_on with
  | empty => simp [raw,partition,vacant]
  | @insert i A hi ih =>
    rw [card_insert_of_not_mem hi,pow_succ,mul_assoc]
    exact ih.trans (mul_le_mul_of_nonneg_left (vac_step G u hu hx A i) (by positivity))

theorem spin_birth (i : V) :
    raw G u (spin G i) = u i * raw G u (vacant G (insert i (univ.filter (G.Adj i)))) := by
  let A := insert i (univ.filter (G.Adj i))
  have he (X : State G) : vacant G A X = if Available G X i then 1 else 0 := by
    have hh : Disjoint X.val A ↔ Available G X i := by
      rw [available_iff_neighbors]
      simp [A,disjoint_insert_right,disjoint_left]
      constructor
      · exact fun h => ⟨fun hm => (h hm).1 rfl,fun k hk => (h hk).2⟩
      · exact fun h k hk => ⟨fun he => h.1 (he ▸ hk),h.2 k hk⟩
    simp only [vacant,hh]
  change raw G u (spin G i) = u i * raw G u (vacant G A)
  rw [raw_site G u i,raw_site G u i]
  unfold baseSum
  rw [mul_sum]
  refine sum_congr rfl fun X hh => ?_
  have hi := (mem_filter.mp hh).2
  by_cases ha : Available G X i
  · have hn : ¬ Available G (insertState G X i ha) i := fun h => h.1 (mem_insert_self _ _)
    have hf : spin G i (insertState G X i ha) = 1 := by simp [spin,insertState]
    simp only [dif_pos ha,he,if_pos ha,if_neg hn,hf,show spin G i X = 0 from if_neg hi]
    ring
  · simp [ha,he,hi,spin]

theorem marginal_floor (hu : ∀ k, 0 ≤ u k) (hx : ∀ k, u k ≤ 2)
    {d : ℕ} (hd : ∀ i, (G.neighborSet i).ncard ≤ d) (i : V) :
    u i / 3^(d+1) ≤ prob G u i := by
  let A := insert i (univ.filter (G.Adj i))
  have ha : A.card ≤ d+1 := by
    apply (card_insert_le _ _).trans
    have h : ((univ.filter (G.Adj i) : Finset V) : Set V) = G.neighborSet i := by ext; simp
    have h' := hd i
    rw [← h,Set.ncard_coe_Finset] at h'
    exact Nat.add_le_add_right h' 1
  have hv := vacancy_bound G u hu hx A
  have he : 0 ≤ raw G u (vacant G A) := by
    unfold raw
    exact sum_nonneg fun X _ => mul_nonneg (prod_nonneg fun k _ => hu k)
      (show 0 ≤ vacant G A X by unfold vacant; split <;> norm_num)
  have hp := hv.trans (mul_le_mul_of_nonneg_right (pow_le_pow_right₀
    (by norm_num : (1:ℝ) ≤ 3) ha) he)
  rw [div_le_iff₀ (by positivity : (0:ℝ) < 3^(d+1))]
  apply le_of_mul_le_mul_left _ (partition_pos G u hu)
  rw [← mul_assoc,prob,← raw_normal G u hu,spin_birth]
  exact (by simpa only [A,mul_comm,mul_left_comm,mul_assoc] using
    mul_le_mul_of_nonneg_left hp (hu i))

end
end Transition.Local
#print axioms Transition.Local.marginal_floor
