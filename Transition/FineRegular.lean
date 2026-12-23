import Transition.FineDefect
import Transition.GeometryVacancyScale

namespace Transition.Fine
noncomputable section
open Real Finset Classical EscapeMarks
variable {n d i y : ℕ} (S : Finset (Fin n))

theorem failSized_bound (hn : 0 < n) (hd : 0 < d) (hL : 100000000 ≤ L d)
    (hm : 1.9*L d*n ≤ (S.card:ℝ)*d) (hs : 2*S.card < n) (i y : ℕ) :
    uniformFunctionPairingProb n d (failSized S i y) ≤
      loss n d * uniformFunctionPairingProb n d (noInternalPairs S) := by
  by_cases hc : critical n d i y
  swap
  · rw [paired_zero (fun _ h => hc h.1)]
    unfold loss uniformFunctionPairingProb
    positivity
  let P := uniformFunctionPairingProb n d (noInternalPairs S)
  have hp : 0 ≤ P := by unfold P uniformFunctionPairingProb; positivity
  have ha (D : Finset (Fin n)) (hD : D ∈ powersetCard i univ) :
      uniformFunctionPairingProb n d (fun p => ∃ Y ∈ powersetCard y univ, defect S D Y i p)
        ≤ n.choose y * (tail n d i y * P) := by
    have hh (Y : Finset (Fin n)) (hY : Y ∈ powersetCard y univ) :
        uniformFunctionPairingProb n d (defect S D Y i) ≤ tail n d i y * P := by
      rw [← (mem_powersetCard.mp hY).2]
      exact defect_bound S D Y hn hd (by linarith) hm hs (mem_powersetCard.mp hD).2 hc.2.2
    simpa only [card_powersetCard,card_univ,Fintype.card_fin] using
      union_fixed (powersetCard y univ) (fun Y => defect S D Y i) hh
  have h := union_fixed (powersetCard i univ)
    (fun D p => ∃ Y ∈ powersetCard y univ, defect S D Y i p) ha
  rw [card_powersetCard,card_univ,Fintype.card_fin,← mul_assoc,← mul_assoc, mul_assoc _ _ (tail _ _ _ _)] at h
  exact (pairingProb_mono (fun _ h => h.2)).trans (h.trans
    (mul_le_mul_of_nonneg_right (budget hL hc) hp))

def flaws (p : Pairing n d) :=
  ∃ i ∈ range (n+1), ∃ y ∈ range (n+1), failSized S i y p

def regular (p : Pairing n d) := noInternalPairs S p ∧ ¬ flaws S p

def precise (n d : ℕ) :=
  ((n:ℝ)*d+1)^4 * exp (-(0.05*L d*tiny d)*n) ≤ 1/2

theorem precise_eventually (hd : 0 < d) (hL : 100000000 ≤ L d) :
    ∀ᶠ n : ℕ in Filter.atTop, precise n d := by
  have hpos : 0 < L d := by linarith
  apply Vacancy.degree_decay d 4 (by unfold tiny; positivity) (by norm_num)

theorem regular_bound (hn : 0 < n) (hd : 0 < d) (hL : 100000000 ≤ L d)
    (hm : 1.9*L d*n ≤ (S.card:ℝ)*d) (hs : 2*S.card < n) (hn' : precise n d) :
    uniformFunctionPairingProb n d (noInternalPairs S) ≤
      2 * uniformFunctionPairingProb n d (regular S) := by
  let P := uniformFunctionPairingProb n d (noInternalPairs S)
  have hh := union_fixed (range (n+1)) (fun i p => ∃ y ∈ range (n+1), failSized S i y p)
    (fun i _ => union_fixed (range (n+1)) (failSized S i)
      (fun y _ => failSized_bound S hn hd hL hm hs i y))
  rw [card_range,Nat.cast_add,Nat.cast_one,← mul_assoc,← sq,← mul_assoc,loss,← mul_assoc] at hh
  have ha : ((n:ℝ)+1)^2 * ((n:ℝ)*d+1)^2 ≤ ((n:ℝ)*d+1)^4 := by
    rw [show 4=2+2 by rfl,pow_add]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity)
      (add_le_add (le_mul_of_one_le_right (by positivity) (by exact_mod_cast hd)) le_rfl) _) (by positivity)
  have hb : uniformFunctionPairingProb n d (flaws S) ≤ 1/2*P :=
    hh.trans (mul_le_mul_of_nonneg_right
      ((mul_le_mul_of_nonneg_right ha (exp_nonneg _)).trans hn')
        (by unfold uniformFunctionPairingProb; positivity))
  have hc : P ≤ uniformFunctionPairingProb n d (regular S) +
      uniformFunctionPairingProb n d (flaws S) := by
    unfold P
    rw [pairingProb_as_mean,pairingProb_as_mean,pairingProb_as_mean,← add_div,← sum_add_distrib]
    apply div_le_div_of_nonneg_right _ (by positivity)
    apply sum_le_sum
    intro p _
    unfold regular
    split_ifs <;> first | norm_num | tauto
    all_goals tauto
  change P ≤ _
  linarith

end
end Transition.Fine
