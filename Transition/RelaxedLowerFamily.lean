import Transition.RelaxedLowerFirst
import Transition.PairingInsertion
namespace Transition.Relaxed
open Real Filter Finset P8Hardcore
noncomputable section
open Classical
variable {n d : ℕ} {J η : ℝ}

def Enough (G : Graph n) (d : ℕ) (J η : ℝ) :=
  ∀ B : Finset (Fin n), (B.card:ℝ) ≤ J*N n d → G.IsIndepSet (B : Set (Fin n)) →
    (1-η)*((n:ℝ)*P8Hardcore.Pairing.vacancyFraction d (B.card/n)) ≤
      (candidates G ∅ true B).card

theorem enough_iff (p : SimpleFunctionPairing n d) (S B : Finset (Fin n)) :
    firstGood B true η (observe S B true p.val) ↔
    (1-η)*((n:ℝ)*P8Hardcore.Pairing.vacancyFraction d (B.card/n)) ≤
      (candidates (graphOfPairing p).val ∅ true B).card := by
  rw [← candidateVertices_graph,candidateVertices,if_pos rfl,sdiff_empty,
    untouched_eq,firstGood,untouched_eq]
  simp only [forall_const]

theorem enough_whp (hd : 1000 ≤ d) (hL : 0 ≤ L d)
    (hη : 0 < η) (he : η ≤ 1) (hJ : 0 ≤ J) (hu : J ≤ 0.09)
    (hc : 32*(1+J*L d) ≤ (d:ℝ)*η^2) :
    WithHighProbabilityDegree d fun _ G => Enough G d J η := by
  have hd' : 0 < d := by omega
  apply function_pairing_whp d _ (fun n p => ∃ B ∈ firstFamily n d J, firstFailure η B p)
  · intro n p hf
    unfold Enough at hf
    push_neg at hf
    obtain ⟨B,hB,hi,h⟩ := hf
    exact ⟨B,(first_family_mem B hJ).mpr hB,no_pairs p B hi,
      fun hg => not_le.mpr h ((enough_iff p ∅ B).mp hg)⟩
  intro ε hε
  filter_upwards [eventually_gt_atTop (0:ℕ),poly_decay d (by positivity : 0 < η^2/32)
    (by positivity : 0 < ε/2)] with n hn ht _
  have hp : 0 < N n d := by unfold N; positivity
  have hh := union_prob (firstFamily n d J) (d:=d) (firstFailure η)
    (fun B hB => first_tail hn hd hη he B (((first_family_mem B hJ).mp hB).trans
      (mul_le_mul_of_nonneg_right hu hp.le)))
  refine hh.trans ((mul_le_mul_of_nonneg_right (first_family_size hd' hL hJ hu) (by positivity)).trans ?_)
  rw [mul_left_comm,← exp_add]
  have h₁ := mul_le_mul_of_nonneg_left hc hp.le
  have h₂ : N n d*d = n := div_mul_cancel₀ _ (by positivity)
  have h₃ : N n d*(1+J*L d)+-((n:ℝ)*η^2/16) ≤ -(η^2/32)*n := by
    linarith [congrArg (· * η^2) h₂]
  have h₄ : (n:ℝ)*d+1 ≤ ((n:ℝ)*d+1)^4 := by
    simpa only [pow_one] using pow_le_pow_right₀
      (le_add_of_nonneg_left (by positivity : 0 ≤ (n:ℝ)*d) : 1 ≤ (n:ℝ)*d+1) (by decide : 1 ≤ 4)
  refine le_trans (mul_le_mul (mul_le_mul_of_nonneg_left h₄ (by norm_num : (0:ℝ) ≤ 2))
    (exp_le_exp.mpr h₃) (exp_nonneg _) (by positivity)) ?_
  linarith
end
end Transition.Relaxed
