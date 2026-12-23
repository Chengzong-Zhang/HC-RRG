import Transition.EscapeCondition
import Transition.EscapeRestBudget
import Transition.EscapeRest

namespace Transition.EscapeMarks
noncomputable section
open Real Finset Classical
variable {n d m h y : ℕ} {s : ℝ}

def rare (S H Y : Finset (Fin n)) (p : Pairing n d) :=
  noInternalPairs S p ∧ Y ⊆ univ \ S ∧
  ∀ i ∈ Y, (hitsB (S \ H) p i:ℝ) < 0.003*L d

def sized (n d m h y : ℕ) (p : Pairing n d) :=
  (h:ℝ) ≤ 0.06*L d*N n d ∧ (h:ℝ) ≤ 3*y ∧ eps d * N n d ≤ y ∧
  ∃ S ∈ powersetCard m univ, ∃ H ∈ powersetCard h S, ∃ Y ∈ powersetCard y univ, rare S H Y p

theorem rare_bound (S H Y : Finset (Fin n))
    (hn : 0 < n) (hd : 0 < d) (he : Even (n*d)) (hL : 0 < L d)
    (hr : RestRange s n d S.card) (hh : (H.card:ℝ) ≤ 0.06*L d*N n d) :
    uniformFunctionPairingProb n d (rare S H Y) ≤ restBase n d S.card Y.card := by
  by_cases hy : Y ⊆ univ \ S
  swap
  · rw [paired_zero (fun _ h => hy h.2.1)]
    unfold restBase
    positivity
  have hS := rest_density hn hd S H hr hh
  let bad := fun p : Pairing n d => ∀ i ∈ Y, (hitsB (S \ H) p i:ℝ) < 0.003*L d
  have hq : 0 ≤ ((n:ℝ)*d+1)^2 * exp (-1.85*L d*Y.card) := by positivity
  have ha := paired_fiber S ∅ (fun _ => True) bad hq (fun p hp _ => by
    refine le_trans (le_of_eq ?_) (rest_tail S H Y p hp hy hn hd hL le_rfl hS hr.small)
    apply congrArg (fun x : ℝ => x/Fintype.card (ExposureAndIndependent S ∅ true p))
    apply sum_congr rfl
    intro q _
    unfold bad
    split_ifs <;> first | rfl | contradiction)
  refine le_trans ?_
    (ha.trans (mul_le_mul_of_nonneg_left (paired_ind S hn hd he) hq))
  exact pairingProb_mono (fun _ h => ⟨h.1,trivial,h.2.2⟩)

theorem sized_bound (hn : 0 < n) (hd : 0 < d) (he : Even (n*d)) (hs : Scale d s)
    (hL : 1000000 ≤ L d) (hN : 1 ≤ exp (-0.33*L d)*N n d)
    (hr : RestRange s n d m) (h y : ℕ) :
    uniformFunctionPairingProb n d (sized n d m h y) ≤
      ((n:ℝ)*d+1)^6 * exp (-(0.01*L d*eps d*N n d)) := by
  by_cases hz : (h:ℝ) ≤ 0.06*L d*N n d ∧ (h:ℝ) ≤ 3*y ∧ eps d * N n d ≤ y
  swap
  · rw [paired_zero (fun _ h => hz ⟨h.1,h.2.1,h.2.2.1⟩)]
    positivity
  refine le_trans ?_ (rest_budget hn hd hs hL hN hr hz.2.1 hz.2.2)
  let U := (univ : Finset (Fin n))
  have hcard (i : ℕ) : (powersetCard i U).card = n.choose i := by simp [U]
  have hS (S : Finset (Fin n)) (hS : S ∈ powersetCard m U) :
      uniformFunctionPairingProb n d (fun p => ∃ H ∈ powersetCard h S,
        ∃ Y ∈ powersetCard y U, rare S H Y p) ≤
      m.choose h*((n.choose y:ℝ)*restBase n d m y) := by
    have hm := (mem_powersetCard.mp hS).2
    have hH (H : Finset (Fin n)) (hH : H ∈ powersetCard h S) :
        uniformFunctionPairingProb n d (fun p => ∃ Y ∈ powersetCard y U, rare S H Y p) ≤
        (n.choose y:ℝ)*restBase n d m y := by
      rw [← hcard]
      apply union_fixed
      intro Y hY
      have h' := (mem_powersetCard.mp hH).2
      have hy := (mem_powersetCard.mp hY).2
      rw [← hm,← hy]
      exact rare_bound S H Y hn hd he (by linarith) (hm.symm ▸ hr) (by rw [h']; exact hz.1)
    simpa only [card_powersetCard,hm] using union_fixed (powersetCard h S) (fun H p => ∃ Y ∈ powersetCard y U, rare S H Y p)
      (q:=(n.choose y:ℝ)*restBase n d m y) hH
  have hbound := union_fixed (powersetCard m U)
    (fun S p => ∃ H ∈ powersetCard h S, ∃ Y ∈ powersetCard y U, rare S H Y p) hS
  rw [hcard] at hbound
  refine le_trans ?_ hbound
  exact pairingProb_mono (fun _ h => h.2.2.2)

end
end Transition.EscapeMarks
#print axioms Transition.EscapeMarks.sized_bound
