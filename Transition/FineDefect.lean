import Transition.FineDenseTail
import Transition.EscapeCondition
import Transition.EscapeEntropy

namespace Transition.Fine
noncomputable section
open Real Finset Classical EscapeMarks
variable {n d i y : ℕ} (S D Y : Finset (Fin n))

def tiny (d : ℕ) := exp (-1.75*L d)
def tail (n d i y : ℕ) :=
  ((n:ℝ)*d+1)^2 * exp ((if i = 0 then -1.85 else -14)*L d*y)

def defect (i : ℕ) (p : Pairing n d) :=
  noInternalPairs S p ∧ Y ⊆ univ \ S ∧
  (if i = 0 then ∀ v ∈ Y, (hitsB S p v:ℝ) < 0.003*L d
   else ∀ v ∈ Y, (hitsB (S \ (S \ D)) p v:ℝ) ≥ 0.003*L d)

set_option maxHeartbeats 750000 in
theorem defect_bound (hn : 0 < n) (hd : 0 < d) (hL : 1 ≤ L d)
    (hm : 1.9*L d*n ≤ (S.card:ℝ)*d) (hs : 2*S.card < n)
    (hD : D.card = i) (hi : 2*d*(i:ℝ) ≤ n*exp (-5000)) :
    uniformFunctionPairingProb n d (defect S D Y i) ≤
      tail n d i Y.card * uniformFunctionPairingProb n d (noInternalPairs S) := by
  have hq : 0 ≤ tail n d i Y.card := by unfold tail; positivity
  by_cases hy : Y ⊆ univ \ S
  swap
  · rw [paired_zero (fun _ h => hy h.2.1)]
    unfold uniformFunctionPairingProb
    positivity
  by_cases hz : i = 0
  · let bad := fun p : Pairing n d => ∀ v ∈ Y, (hitsB S p v:ℝ) < 0.003*L d
    refine le_trans ?_ (paired_fiber S ∅ (fun _ => True) bad hq ?_)
    · exact pairingProb_mono (fun p h => ⟨h.1,trivial,by simpa [defect,hz,bad] using h.2.2⟩)
    intro p hp _
    have hx := rest_tail S ∅ Y p hp hy hn hd (by linarith : 0 < L d) le_rfl
      (by simpa using hm) (by omega)
    rw [tail,if_pos hz]
    refine le_trans (le_of_eq ?_) hx
    apply congrArg (fun x : ℝ => x/Fintype.card (ExposureAndIndependent S ∅ true p))
    apply sum_congr rfl
    intro q _
    simp only [bad,sdiff_empty]
    split_ifs <;> first | rfl | contradiction
  · let bad := fun p : Pairing n d => ∀ v ∈ Y, (hitsB (S \ (S \ D)) p v:ℝ) ≥ 0.003*L d
    refine le_trans ?_ (paired_fiber S ∅ (fun _ => True) bad hq ?_)
    · exact pairingProb_mono (fun p h => ⟨h.1,trivial,by simpa [defect,hz,bad] using h.2.2⟩)
    intro p hp _
    have hc : (S \ (S \ D)).card ≤ i := by
      rw [← hD]
      apply card_le_card
      intro v hv
      simp only [mem_sdiff] at hv
      tauto
    have h : 2*d*((S \ (S \ D)).card:ℝ) ≤ n*exp (-5000) :=
      (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hc) (by positivity)).trans hi
    rw [tail,if_neg hz]
    refine le_trans (le_of_eq ?_) (dense_tail S (S \ D) Y p hp hy hn hd hL le_rfl h hs)
    apply congrArg (fun x : ℝ => x/Fintype.card (ExposureAndIndependent S ∅ true p))
    apply sum_congr rfl
    intro q _
    unfold bad
    split_ifs <;> first | rfl | contradiction

def critical (n d i y : ℕ) :=
  (n:ℝ)*tiny d ≤ y ∧ i ≤ 2*y ∧ 2*d*(i:ℝ) ≤ n*exp (-5000)

def failSized (i y : ℕ) (p : Pairing n d) :=
  critical n d i y ∧ ∃ D ∈ powersetCard i univ, ∃ Y ∈ powersetCard y univ, defect S D Y i p

def loss (n d : ℕ) :=
  ((n:ℝ)*d+1)^2 * exp (-(0.05*L d*tiny d)*n)

theorem budget (hL : 100000000 ≤ L d) (hc : critical n d i y) :
    (n.choose i:ℝ) * (n.choose y * tail n d i y) ≤ loss n d := by
  have ha := Relaxed.binomial_tilt n i (exp_pos (-1.75*L d))
  have hb := Relaxed.binomial_tilt n y (exp_pos (-1.75*L d))
  have hh := mul_le_mul ha hb (by positivity) (by positivity)
  rw [← exp_add,log_exp] at hh
  unfold tail loss
  rw [mul_left_comm (n.choose y:ℝ),mul_left_comm (n.choose i:ℝ),← mul_assoc (n.choose i:ℝ)]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  refine (mul_le_mul_of_nonneg_right hh (exp_nonneg _)).trans ?_
  rw [← exp_add,exp_le_exp]
  have hy := hc.1
  unfold tiny at *
  have h := mul_le_mul_of_nonneg_left hy (show 0 ≤ L d by linarith)
  have hy' := mul_le_mul_of_nonneg_right hL (Nat.cast_nonneg (α:=ℝ) y)
  have hi : (i:ℝ) ≤ 2*y := by exact_mod_cast hc.2.1
  split
  · subst i
    rw [Nat.cast_zero]
    linarith only [hy,h,hy',Nat.cast_nonneg (α:=ℝ) y]
  · linarith only [hy,h,hy',Nat.cast_nonneg (α:=ℝ) y,
      mul_le_mul_of_nonneg_left hi (show 0 ≤ L d by linarith)]

end
end Transition.Fine
