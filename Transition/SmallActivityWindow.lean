import Transition.SmallActivityPoincare

namespace Transition
open P8Hardcore Filter Real
noncomputable section
open Classical

/-- Only the analytic estimate in the closed upper subinterval of Theorem 1.2.
The constants and the graph event are simultaneous over the fields. -/
def WindowLSI : Prop := ∀ᶠ d : ℕ in atTop, ∃ C : ℝ, 0 < C ∧
  WithHighProbabilityDegree d fun _ G => ∀ s b₁, Scale d s → Turn d s b₁ →
    ∀ b : ℝ, b ≤ b₁ - power d (-0.24) → 1/(2*(d:ℝ)) ≤ exp b →
      ∀ g, entropySq G (exp b) g ≤ C * birthEnergy G (fun _ => exp b) g

namespace Small
set_option maxHeartbeats 650000
attribute [local instance high] stateFintype
variable {n d : ℕ} {z a A C : ℝ}

theorem fast_mono (G : Graph n) (hn : 1 ≤ n) (hf : Fast G z a A) {a' A' : ℝ}
    (hl : a' ≤ a) (hu : A ≤ A') : Fast G z a' A' := by
  intro ε he he'
  have hn1 : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hc : 0 ≤ Real.log (n / ε) := Real.log_nonneg ((one_le_div he).mpr (by linarith))
  obtain ⟨t,hfirst,h1,h2⟩ := hf ε he he'
  exact ⟨t,hfirst,(mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hl (Nat.cast_nonneg n)) hc).trans h1,
    h2.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hu (Nat.cast_nonneg n)) hc)⟩

theorem bounded_degree (G : Graph n) (hd : ∀ i, (G.neighborSet i).ncard ≤ d) :
    ∀ i, degreeInto G Finset.univ i ≤ d := by
  intro i
  have h : (↑(Finset.univ.filter (G.Adj i)) : Set (Fin n)) = G.neighborSet i := by
    ext j
    simp
  have hh := hd i
  rw [← h,Set.ncard_coe_Finset] at hh
  exact hh

theorem finite_window (hd : 0 < d) (C : ℝ) (hc : 1 ≤ C) :
    ∃ a A : ℝ, 0 < a ∧ 0 < A ∧ ∀ᶠ n : ℕ in atTop,
    ∀ G : Graph n, (∀ i, (G.neighborSet i).ncard ≤ d) → ∀ s b₁, Turn d s b₁ →
    (∀ b : ℝ, b ≤ b₁ - power d (-0.24) → 1/(2*(d:ℝ)) ≤ exp b →
      ∀ g, entropySq G (exp b) g ≤ C * birthEnergy G (fun _ => exp b) g) →
    FastWindow G d b₁ a A := by
  let l := 1/(3*C)
  let a := min (1/66) (min l (1/(200*d+2:ℝ)))
  let A := max 4 (max C (timeCost d C))
  have hc0 := zero_lt_one.trans_le hc
  have hl : 0 < l := by unfold l; positivity
  have ha1 : a ≤ 1/66 := min_le_left _ _
  have ha2 : a ≤ l := (min_le_right _ _).trans (min_le_left _ _)
  have ha3 : a ≤ 1/(200*d+2:ℝ) := (min_le_right _ _).trans (min_le_right _ _)
  have hA1 : 4 ≤ A := le_max_left _ _
  have hA2 : C ≤ A := (le_max_left _ _).trans (le_max_right _ _)
  have hA3 : timeCost d C ≤ A := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨a,A,by unfold a; positivity,by linarith,?_⟩
  filter_upwards [eventually_ge_atTop 2,small_activity d hd,lower_of_gap d hd l hl]
    with n hn hsmall hlow
  letI : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  intro G hdeg s b₁ ht hlsi b hb
  have hz := Real.exp_pos b
  have hz2 : exp b ≤ 2 := by
    have hp : 0 ≤ power d (-0.24) := by unfold power; positivity
    have h := Real.exp_le_exp.mpr (show b ≤ Real.log 1.05 by linarith [ht.2.1])
    rw [Real.exp_log (by norm_num : (0:ℝ) < 1.05)] at h
    linarith
  have hn0 : (0:ℝ) < n := Nat.cast_pos.mpr (by omega)
  refine ⟨?_,?_,?_,fun hz' => enlarge_lsi G hz (hlsi b hb hz') hA2⟩
  · rcases le_total (exp b) (1/(2*(d:ℝ))) with hz'|hz'
    · exact fast_mono G (by omega) (hsmall G hdeg _ hz hz').1 ha1 hA1
    · apply fast_mono G (by omega) _ ha3 hA3
      intro ε he he'
      obtain ⟨t,hfirst,hbound⟩ := lsi_first G hd hz hz' hz2 hc (hlsi b hb hz') he he'
      have hlower := hlow G (bounded_degree G hdeg) _ hz hz2
        (gap_lsi G hz hz2 hc (hlsi b hb hz')) ε he he' t
        ((first_bridge G _ ε _).mp hfirst).1
      exact ⟨t,hfirst,hlower,hbound⟩
  · rcases le_total (exp b) (1/(2*(d:ℝ))) with hz'|hz'
    · have h := (hsmall G hdeg _ hz hz').2.1
      rw [← div_div] at h
      exact (div_le_div_of_nonneg_right (show a ≤ 1/2 by linarith) hn0.le).trans h
    · exact (div_le_div_of_nonneg_right ha2 hn0.le).trans
        (gap_lsi G hz hz2 hc (hlsi b hb hz'))
  · rw [gap_bridge]
    have h := gap_upper (Fin n) G _ hz
    rw [Fintype.card_fin] at h
    exact h.trans (div_le_div_of_nonneg_right (by linarith) hn0.le)

end Small

/-- All discrete-time, small-field and spectral conclusions of 1.2 now
follow from the large-field classical log-Sobolev inequality alone. -/
theorem theorem12_of_window_lsi (h : WindowLSI) : Theorem12 := by
  refine ⟨thresholds_proved,?_⟩
  filter_upwards [eventually_ge_atTop 1,h] with d hd hh
  obtain ⟨C,hc,hg⟩ := hh
  obtain ⟨a,A,ha,hA,hf⟩ := Small.finite_window hd (max C 1) (le_max_right _ _)
  obtain ⟨m,hm⟩ := eventually_atTop.1 hf
  refine ⟨a,A,ha,hA,fun η hη => ?_⟩
  obtain ⟨M,hM⟩ := hg η hη
  refine ⟨max m M,fun n hn he hdn => (hM n (le_trans (le_max_right _ _) hn) he hdn).trans ?_⟩
  unfold uniformProb
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  apply Nat.cast_le.mpr
  apply Finset.card_le_card
  intro G hG
  have hw := (Finset.mem_filter.mp hG).2
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩
  intro s b₁ hs ht
  refine hm n (le_trans (le_max_left _ _) hn) G.val (fun i => (G.property i).le) s b₁ ht ?_
  intro b hb hz
  exact Small.enlarge_lsi G.val (exp_pos b) (hw s b₁ hs ht b hb hz) (le_max_left _ _)

theorem theorem12_iff_window_lsi : Theorem12 ↔ WindowLSI := by
  refine ⟨?_,theorem12_of_window_lsi⟩
  intro h
  filter_upwards [h.2] with d hd
  obtain ⟨a,A,_,hA,hg⟩ := hd
  refine ⟨A,hA,fun η hη => ?_⟩
  obtain ⟨N,hN⟩ := hg η hη
  exact ⟨N,fun n hn he hdn => (hN n hn he hdn).trans
    (prob_mono fun G hG s b₁ hs ht b hb => (hG s b₁ hs ht b hb).2.2.2)⟩

end
end Transition

#print axioms Transition.theorem12_iff_window_lsi
