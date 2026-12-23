import Transition.EscapeAllFlow

namespace Transition.EscapeMarks
open Classical Real Finset Filter P8Hardcore MeasureTheory
open scoped Topology
noncomputable section
set_option maxHeartbeats 1700000

variable {d : ℕ} {s : ℝ} {n : ℕ → ℕ} {G : ∀ i, Graph (n i)}
  {S : ∀ i, Finset (Fin (n i))} {w : ℕ → ℝ} {f : ∀ i, State (G i) → ℝ}

theorem all_gap_limit {μ : Measure (Row d)} [IsProbabilityMeasure μ]
    (r : SharpDegree d) (hn : Tendsto n atTop atTop)
    (hh : ∀ i, FlowData d (G i) (S i) (w i))
    (hr : ∀ i, RestConclusion d s (n i) (G i))
    (hm : ∀ i, ⌊(s-(d:ℝ)^(-0.33:ℝ))*N (n i) d⌋₊ ≤ (S i).card)
    {z : ℝ} (hw : Tendsto w atTop (𝓝 z))
    (hf : ∀ i, normSq (law (G i) (w i)) (f i) = 1)
    (hs : ∀ i X, f i X ≠ 0 →
      ((X.val \ S i).card:ℝ) ≤ 0.02*L d*N (n i) d)
    (hD : Tendsto (fun i => dirichlet (law (G i) (w i)) (heatBath (G i) (w i)) (f i))
      atTop (𝓝 0))
    (hl : RowLimit d G S w f μ) :
    ∀ᵐ x ∂μ, ∀ j, gapTest j x ≤ 0 := by
  let A := ∫ x, totalGap x ∂μ
  let B := ((d:ℝ)*((1+2*d)*bound d))
  have ht (t : ℝ) (ht : 0 < t) : 2*t*A ≤ B*(4.1*t^2)+2*t^2*d := by
    have hL := (hl.test r hh (total_continuous d)).const_mul (2*t)
    have hR := (((hD.mul (hw.const_add 1)).add_const (4.1*t^2)).const_mul B).add_const (2*t^2*d)
    simp only [zero_mul,zero_add] at hR
    refine le_of_tendsto_of_tendsto hL hR ?_
    filter_upwards [hn.eventually (mult_uniform d (div_pos ht (bound_pos d)))] with i hi
    letI : NeZero (n i) := ⟨(hh i).hn.ne'⟩
    exact all_young r (hh i) (hr i) (hm i) ht hi (f i) (hf i) (hs i)
  let C := B*4.1+2*(d:ℝ)
  have hlim : Tendsto (fun k : ℕ => C*(1/((k:ℝ)+1))) atTop (𝓝 0) := by
    simpa using tendsto_one_div_add_atTop_nhds_zero_nat.const_mul C
  have ha : 2*A ≤ 0 := by
    refine ge_of_tendsto hlim (Eventually.of_forall fun k => ?_)
    have hk : 0 < 1/((k:ℝ)+1) := by positivity
    apply le_of_mul_le_mul_left _ hk
    unfold C
    linarith only [ht _ hk]
  have hi := (total_continuous d).continuousOn.integrableOn_compact (μ := μ)
    (show IsCompact (rows d) from isCompact_Icc)
  rw [IntegrableOn,Measure.restrict_eq_self_of_ae_mem hl.1] at hi
  have hzero : A = 0 := le_antisymm (by linarith only [ha]) (integral_nonneg total_nonneg)
  filter_upwards [(integral_eq_zero_iff_of_nonneg total_nonneg hi).mp hzero] with x hx j
  have hu : multiplier x j * gapTest j x ≤ totalGap x :=
    single_le_sum (f := fun k => multiplier x k * gapTest k x) (fun k _ => mult_gain x k)
      (mem_univ _)
  by_contra! hj
  have hm' : 0 < multiplier x j := lt_min (exp_pos _) (hj.trans_le (le_max_left _ _))
  exact (not_lt_of_ge (hu.trans_eq hx)) (mul_pos hm' hj)

/-- The final positive-part test, with the correction for discarded heavy
anchor vertices. No slack is spent in the limiting inequality. -/
def last (x : Row d) (z : ℝ) :=
  let θ := z/(1+z)
  let ρ := 1-θ
  let F := (d:ℝ)*z*exp (-x.2.2.2.1-θ*column x 0)
  let ε := (d:ℝ)^(-0.202:ℝ)
  covered x ≤ 0.05*L d →
    F*(ρ*column x 0 + ∑ i ∈ Ico 1 (K d), column x i / ((i:ℝ)+1)) +
      3*(x.2.2.2.1 - F) - (3+F)*ε ≤ covered x

theorem last_of_gap {x : Row d} {z : ℝ} (r : SharpDegree d)
    (hz : x.1 = z) (ht : x.2.1 = z/(1+z))
    (hg : gapTest (some none) x ≤ 0) : last x z := by
  intro hc
  have he : (d:ℝ)^(-0.202:ℝ) = eps d := by
    rw [Real.rpow_def_of_pos (Nat.cast_pos.mpr r.hd),eps,L,mul_comm]
  have hs : weightedExcess d (tiltedColumn x) =
      (1-z/(1+z))*column x 0 + (∑ i ∈ Ico 1 (K d), column x i / ((i:ℝ)+1)) - 3 := by
    rw [weightedExcess,← sum_range_add_sum_Ico _ r.ks.1,sum_range_one]
    have hh : (∑ i ∈ Ico 1 (K d), tiltedColumn x i / ((i:ℝ)+1)) =
        ∑ i ∈ Ico 1 (K d), column x i / ((i:ℝ)+1) := by
      refine sum_congr rfl fun i hi => ?_
      simp only [tiltedColumn,if_neg (Nat.ne_of_gt (mem_Ico.mp hi).1),one_mul]
    rw [hh]
    simp [tiltedColumn,ht]
  simp only [gapTest,outflow,payoff,activity,hz,ht,hs,max_eq_right (sub_nonpos.mpr hc),
    mul_zero,add_zero] at hg
  rw [he]
  linarith only [hg]

def EscapeLast : Prop :=
  ∀ᶠ d : ℕ in atTop, ∃ E, WithHighProbabilityDegree d E ∧
    ∀ s, Scale d s → ∀ (n : ℕ → ℕ) (G : ∀ i, Graph (n i)) (S : ∀ i, Finset (Fin (n i)))
      (w : ℕ → ℝ) (z : ℝ) (f : ∀ i, State (G i) → ℝ)
      (μ : Measure (Row d)), IsProbabilityMeasure μ →
      Tendsto n atTop atTop → (∀ i, 0 < n i) → (∀ i, E (n i) (G i)) →
      (∀ i v, ((G i).neighborSet v).ncard = d) →
      (∀ i, (G i).IsIndepSet (S i : Set (Fin (n i)))) →
      (∀ i, ⌊(s-(d:ℝ)^(-0.33:ℝ))*N (n i) d⌋₊ ≤ (S i).card) →
      Tendsto w atTop (𝓝 z) → (∀ i, 0 < w i ∧ w i ≤ 1.05) →
      (∀ i, normSq (law (G i) (w i)) (f i) = 1) →
      (∀ i X, f i X ≠ 0 → ((X.val \ S i).card:ℝ) ≤ 0.02*L d*N (n i) d) →
      Tendsto (fun i => dirichlet (law (G i) (w i)) (heatBath (G i) (w i)) (f i))
        atTop (𝓝 0) →
      (∀ g : Row d → ℝ, Continuous g → (∃ M : ℝ, ∀ x, |g x| ≤ M) →
        Tendsto (fun i => rowAverage (G i) (S i) (w i) (f i) g) atTop (𝓝 (∫ x, g x ∂μ))) →
      ∀ᵐ x ∂μ, displayed d z x.2.2.2.1 (column x) ∧ last x z

theorem escape_last_proved : EscapeLast := by
  filter_upwards [sharp_degree,escape_marks_simultaneous] with d r h
  refine ⟨_,h,?_⟩
  intro s hs' n G S w z f μ hμ hn hn' he hreg hS hm hw hw' hf hs hD hl
  have hh (i : ℕ) : FlowData d (G i) (S i) (w i) :=
    ⟨hn' i,(hw' i).1,(hw' i).2,fun v => (hreg i v).le,(he i).1,hS i⟩
  have hL := weak_row_limit r hh hl
  filter_upwards [row_coordinates r hh hw hf hL,all_gap_limit r hn hh (fun i => ((he i).2 s hs').1) hm hw hf hs hD hL]
    with x hx hb
  exact ⟨displayed_of_balance r.hd hx.1 hx.2 (balance_of_gap r.ks.1 x (fun j _ => hb j)),
    last_of_gap r hx.1 hx.2 (hb (some none))⟩


end
end Transition.EscapeMarks
#print axioms Transition.EscapeMarks.all_gap_limit
#print axioms Transition.EscapeMarks.escape_last_proved
