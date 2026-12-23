import Transition.EscapeMove
import Transition.EscapeViolation

namespace Transition.EscapeMarks
noncomputable section
open Classical Finset Real P8Hardcore
variable {n d : ℕ} {s w : ℝ} (G : Graph n) (S B : Finset (Fin n))

def probe (j : Probe d) (B : Finset (Fin n)) (v : Fin n) := markTest G S B j v

theorem mark_raw (j : Probe d) (v : Fin n) :
    markTest G S B j v = max (payoff j (counts G S B v)) 0 := rfl

theorem plus_profile (w : ℝ) :
    weightedExcess d (tiltedColumn (data G S B w d)) =
    weightedExcess d (profile G S B d (w/(1+w))) := by
  unfold weightedExcess
  apply congrArg (fun t : ℝ => t-3)
  exact sum_congr rfl fun i hi => by rw [data_tilt G S B w (mem_range.mp hi).le]

theorem probe_birth (r : SharpDegree d) (hn : 0 < n)
    (hw : 0 ≤ w) (hu : w ≤ 1.05) (hs : BirthConclusion d n G)
    (hS : G.IsIndepSet (S : Set (Fin n))) (hB : G.IsIndepSet (B : Set (Fin n)))
    (hSB : Disjoint S B) (hb : (B.card:ℝ) ≤ 0.02*L d*N n d) (j : Probe d) :
    let x := data G S B w d
    activity x * (payoff j (tiltedColumn x)-eps d) ≤
      w/N n d * births G S w (probe G S j) B := by
  have hd := r.hd
  have hN : 0 < N n d := by unfold N; positivity
  have h := hs S B hS hB hSB ((div_le_iff₀ hN).mpr hb) w hw hu
  have hh : BirthInequality G S B d w (probe G S j B)
      (payoff j (tiltedColumn (data G S B w d))) := by
    rw [show probe G S j B = fun v => max (payoff j (counts G S B v)) 0 by rfl]
    rcases j with _|(_|i)
    · simpa only [probe,markTest,payoff,max_eq_left zero_le_one] using h.1
    · simp only [probe,markTest,payoff,plus_profile]
      exact h.2.2
    · have hc (v : Fin n) : 0 ≤ counts G S B v i.val := Nat.cast_nonneg _
      simp only [probe,markTest,payoff,max_eq_left (hc _),data_tilt G S B w i.isLt.le]
      exact h.2.1 i.val i.isLt
  dsimp only
  unfold BirthInequality at hh
  dsimp only at hh
  rw [neg_pow hd] at hh
  unfold activity
  rw [data_col G S B w (Nat.zero_le _)]
  refine hh.trans_eq ?_
  unfold births
  apply congrArg (fun x : ℝ => w/N n d*x)
  exact sum_congr rfl fun v _ => mul_comm _ _

theorem crude_death (hn : 0 < n) (hd : 0 < d)
    (hG : ∀ i, (G.neighborSet i).ncard ≤ d) (j : Probe d) :
    deaths (probe G S j) B / N n d ≤ (d:ℝ)*limitScore d := by
  have hN : 0 < N n d := by unfold N; positivity
  have hc : (B.card:ℝ) ≤ n := Nat.cast_le.mpr (by simpa using card_le_univ B)
  apply (div_le_iff₀ hN).mpr
  calc
    _ ≤ ∑ _ ∈ B, limitScore d := sum_le_sum fun v _ =>
      (markTest_bounds G S (B.erase v) hG j v).2
    _ ≤ _ := by
      rw [sum_const,nsmul_eq_mul,N]
      exact (mul_le_mul_of_nonneg_right hc (by unfold limitScore; positivity)).trans_eq
        (by field_simp; ring)

theorem probe_death (r : SharpDegree d) (hn : 0 < n)
    (hG : ∀ i, (G.neighborSet i).ncard ≤ d) (hr : RestConclusion d s n G)
    (hS : G.IsIndepSet (S : Set (Fin n)))
    (hm : ⌊(s-(d:ℝ)^(-0.33:ℝ))*N n d⌋₊ ≤ S.card) (hSB : Disjoint S B)
    (j : Probe d) (w : ℝ) :
    deaths (probe G S j) B/N n d ≤ outflow j (data G S B w d) := by
  have hd := r.hd
  have hN : 0 < N n d := by unfold N; positivity
  rcases j with _ | (_ | i)
  · simp [deaths,probe,markTest,payoff,outflow,data]
  · rw [outflow,data_covered]
    change _ ≤ deficit G S B d - 3*(B.card/N n d)+3*eps d +
      penalty d * max (deficit G S B d - 0.05*L d) 0
    by_cases hc : deficit G S B d ≤ 0.06*L d
    · exact (death_plus G S B hr hn hd r.ks.1 hS hm hSB hc).trans
        (le_add_of_nonneg_right (mul_nonneg (by unfold penalty limitScore; positivity)
          (le_max_right _ _)))
    · refine (crude_death G S B hn hd hG _).trans ?_
      have he : 0 ≤ eps d := exp_nonneg _
      have ht : 1 ≤ max (deficit G S B d - 0.05*L d) 0 :=
        le_trans (by linarith [r.hL]) (le_max_left _ _)
      have hb : (B.card:ℝ)/N n d ≤ d := by
        rw [div_le_iff₀ hN,N,mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hd.ne')]
        exact Nat.cast_le.mpr (by simpa using card_le_univ B)
      have hP : (d:ℝ)*(limitScore d+3) ≤
          penalty d * max (deficit G S B d-0.05*L d) 0 := by
        unfold penalty
        have hp : 0 ≤ (d:ℝ)*(limitScore d+3) := by unfold limitScore; positivity
        linarith only [hp,mul_le_mul_of_nonneg_left ht hp]
      linarith only [hP,hb,he,hc,r.hL]
  · have hc (v : Fin n) : 0 ≤ counts G S (B.erase v) v i.val := Nat.cast_nonneg _
    simp only [deaths,probe,markTest,payoff,max_eq_left (hc _),deaths_single,outflow]
    rw [data_col G S B w i.isLt]
    exact le_of_eq (by ring)

end
end Transition.EscapeMarks
#print axioms Transition.EscapeMarks.probe_birth
#print axioms Transition.EscapeMarks.probe_death
