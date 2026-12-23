import Transition.RelaxedCount
import Transition.RelaxedVacancy
import Transition.RelaxedFirstMoment
namespace Transition.Relaxed
open P8Hardcore Real Filter Finset
noncomputable section
open Classical
variable {n d : ℕ}

def smallFamily (n d : ℕ) :=
  (range (countLevel n d+1)).biUnion fun i => powersetCard i (univ : Finset (Fin n))

theorem family_iff (B : Finset (Fin n)) :
    B ∈ smallFamily n d ↔ B.card ≤ countLevel n d := by
  simp [smallFamily,Nat.lt_succ_iff]

theorem family_exp (hn : 0 < n) (hd : 0 < d) (hl : 100000000 ≤ L d) :
    ((smallFamily n d).card : ℝ) ≤ exp (2*N n d*(L d)^2) := by
  have hp : 0 < L d := by linarith
  have ha : 0 < N n d := by unfold N; positivity
  have hh : (countLevel n d:ℝ) ≤ N n d * L d/16 := Nat.floor_le (by positivity)
  have hk : countLevel n d ≤ n := by have := (low_support hn hd hh).2; omega
  have he := card_biUnion_le (s:=range (countLevel n d+1))
    (t:=fun i => powersetCard i (univ : Finset (Fin n)))
  simp only [card_powersetCard,card_univ,Fintype.card_fin] at he
  have hcount := truncated_exp hk hd (m:=0) (z:=1) zero_le_one
  simp only [one_pow,mul_one,pow_zero,one_mul,Nat.cast_zero,zero_mul,add_zero] at hcount
  refine le_trans (Nat.cast_le.mpr he) ?_
  rw [Nat.cast_sum]
  refine hcount.trans (exp_le_exp.mpr ?_)
  have h1 : 1 ≤ (L d)^2 := by nlinarith
  linarith [mul_le_mul_of_nonneg_right hh hp.le,mul_le_mul_of_nonneg_left h1 ha.le]

theorem rate_slack (hd : 0 < d) (hl : 100000000 ≤ L d) :
    2*N n d*(L d)^2 ≤ n * exp (-(L d)/4)/96 := by
  have hp : 0 < L d := by linarith
  have h1 : 192*(L d)^2 ≤ exp (3*L d/4) := by
    rw [← Real.log_le_log_iff (by positivity) (by positivity),Real.log_mul (by norm_num)
      (by positivity),Real.log_pow,Real.log_exp]
    norm_num
    linarith [log_large hl,Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<192)]
  have h2 : exp (3*L d/4) = d * exp (-(L d)/4) := by
    rw [show 3*L d/4 = L d + -(L d)/4 by ring,exp_add,
      show exp (L d) = d by exact exp_log (by positivity)]
  rw [h2] at h1
  have hn : 0 ≤ N n d := by unfold N; positivity
  have h3 : (n:ℝ) = N n d*d := by unfold N; rw [div_mul_cancel₀ _ (by positivity)]
  conv_rhs => rw [h3]
  linarith [mul_le_mul_of_nonneg_left h1 hn]

def badFamily (d n : ℕ) (p : Transition.Pairing n d) :=
  ∃ B ∈ smallFamily n d, few B p

theorem badFamily_prob (hn : 0 < n) (hd : 0 < d) (hl : 100000000 ≤ L d) :
    uniformFunctionPairingProb n d (badFamily d n) ≤
    2*(((n:ℝ)*d+1)^4*exp (-(exp (-(L d)/4)/96)*n)) := by
  have hp : 0 < L d := by linarith
  have hh : (countLevel n d:ℝ) ≤ N n d*L d/16 := Nat.floor_le (by unfold N; positivity)
  have h := union_prob (smallFamily n d) (d:=d) few (fun B hB =>
    few_prob hn hd B ((Nat.cast_le.mpr ((family_iff B).mp hB)).trans hh))
  refine h.trans ((mul_le_mul_of_nonneg_right (family_exp hn hd hl) (by positivity)).trans ?_)
  rw [mul_left_comm,← exp_add,← mul_assoc]
  refine mul_le_mul (mul_le_mul_of_nonneg_left ?_ (by norm_num)) (exp_le_exp.mpr ?_)
    (exp_nonneg _) (by positivity)
  · simpa only [pow_one] using pow_le_pow_right₀
      (le_add_of_nonneg_left (by positivity : 0 ≤ (n:ℝ)*d) : 1 ≤ (n:ℝ)*d+1) (by decide : 1 ≤ 4)
  · linarith [rate_slack (n:=n) hd hl]

theorem candidate_iff {V : Type} [Fintype V] (G : SimpleGraph V) (B : Finset V) (i : V) :
    i ∈ candidates G ∅ true B ↔ i ∉ B ∧ ∀ k ∈ B, ¬G.Adj k i := by
  simp [candidates]

theorem witness (p : SimpleFunctionPairing n d)
    (hw : ¬ ManyInsertions (graphOfPairing p).val d) : badFamily d n p.val := by
  unfold ManyInsertions at hw
  push_neg at hw
  obtain ⟨B,hB,hi,hh⟩ := hw
  refine ⟨B,(family_iff B).mpr hi,no_pairs p B hB,lt_of_le_of_lt ?_ hh⟩
  apply Nat.cast_le.mpr
  apply card_le_card
  rw [untouched_eq]
  intro i h
  obtain ⟨_,h1,h2⟩ := mem_filter.mp h
  refine (candidate_iff _ _ _).mpr ⟨h1,fun k hk ha => ?_⟩
  obtain ⟨a,he⟩ := ((function_pairing_realizes p).2 i k).mp ha.symm
  change (p.val.val (i,a)).1 = k at he
  exact h2 a (he.symm ▸ hk)

theorem many_insertions (hd : 0 < d) (hl : 100000000 ≤ L d) :
    WithHighProbabilityDegree d fun _ G => ManyInsertions G d := by
  apply function_pairing_whp d _ (badFamily d) (fun _ p => witness p)
  intro ε hε
  filter_upwards [eventually_gt_atTop (0:ℕ),poly_decay d
    (by positivity : 0 < exp (-(L d)/4)/96) (by positivity : 0 < ε/2)] with n hn h _
  exact (badFamily_prob hn hd hl).trans (by linarith)

theorem partition_lower_proved : PartitionLower := by
  refine ⟨1/128,by norm_num,?_⟩
  filter_upwards [large_degree] with d hd
  intro ε hε
  obtain ⟨m,hm⟩ := many_insertions hd.1 hd.2 ε hε
  exact ⟨m,fun n hn he hdn => le_trans (hm n hn he hdn)
    (prob_mono (fun G h => count_partition G hd.1 hd.2 hdn h))⟩
end
end Transition.Relaxed
