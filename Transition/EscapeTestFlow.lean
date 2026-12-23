import Transition.EscapeDrift

namespace Transition.EscapeMarks
open Classical Real Finset Filter P8Hardcore
noncomputable section
set_option maxHeartbeats 1250000

variable {d n : ℕ} (G : Graph n) (S B : Finset (Fin n)) {w : ℝ}

def scored (w : ℝ) (j : Probe d) (m : Row d → ℝ) (B : Finset (Fin n)) (v : Fin n) :=
  m (data G S B w d) * probe G S j B v

def SmallMove (d n : ℕ) (m : Row d → ℝ) (δ : ℝ) :=
  ∀ x ∈ rows d, ∀ y ∈ rows d, dist x y ≤ d/N n d → |m x - m y| ≤ δ

theorem smallMove_eventually {m : Row d → ℝ} (hm : Continuous m) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ n in atTop, SmallMove d n m δ := by
  have hc : IsCompact (rows d) := isCompact_Icc
  have hu := hc.uniformContinuousOn_of_continuous hm.continuousOn
  obtain ⟨η,hη,hh⟩ := Metric.uniformContinuousOn_iff.mp hu δ hδ
  filter_upwards [eventually_gt_atTop (0:ℕ),tendsto_natCast_atTop_atTop.eventually
    (eventually_gt_atTop ((d:ℝ)^2/η))] with n hn hn' x hx y hy hxy
  have hl : (d:ℝ)/N n d < η := by
    rw [N,div_div_eq_mul_div,← sq,div_lt_iff₀ (by positivity)]
    exact ((div_lt_iff₀ hη).mp hn').trans_eq (mul_comm _ _)
  simpa only [Real.dist_eq] using (hh x hx y hy (hxy.trans_lt hl)).le

theorem outflow_exact (w : ℝ) (j : Probe d) (hj : j ≠ some none) :
    deaths (probe G S j) B / N n d = outflow j (data G S B w d) := by
  rcases j with _ | (_ | i)
  · simp [deaths,probe,markTest,payoff,outflow,data]
  · exact (hj rfl).elim
  have hc (v : Fin n) : 0 ≤ counts G S (B.erase v) v i.val := Nat.cast_nonneg _
  simp only [deaths,probe,markTest,payoff,max_eq_left (hc _),deaths_single,outflow]
  rw [data_col G S B w i.isLt]
  ring

structure FlowData (d : ℕ) (G : Graph n) (S : Finset (Fin n)) (w : ℝ) : Prop where
  hn : 0 < n
  hw : 0 < w
  hu : w ≤ 1.05
  degree : ∀ i, (G.neighborSet i).ncard ≤ d
  birth : BirthConclusion d n G
  ind : G.IsIndepSet (S : Set (Fin n))

variable {G S}
theorem score_bound (r : SharpDegree d) (h : FlowData d G S w)
    (j : Probe d) {m : Row d → ℝ} {M : ℝ} (hm : ∀ x ∈ rows d, |m x| ≤ M)
    (v : Fin n) : |scored G S w j m B v| ≤ M * limitScore d := by
  unfold scored
  rw [abs_mul]
  obtain ⟨hl,hu⟩ := markTest_bounds G S B h.degree j v
  rw [abs_of_nonneg (show 0 ≤ probe G S j B v from hl)]
  have hM := hm _ (data_mem G S B h.hw.le h.hu h.hn r.hd)
  exact mul_le_mul hM hu hl ((abs_nonneg _).trans hM)

theorem score_drift (r : SharpDegree d) (h : FlowData d G S w)
    (j : Probe d) (hj : j ≠ some none) {m : Row d → ℝ} (hm : ∀ x, 0 ≤ m x)
    {δ : ℝ} (hδ : 0 < δ) (hp : SmallMove d n m δ)
    (hB : G.IsIndepSet (B : Set (Fin n))) (hSB : Disjoint S B)
    (hb : (B.card:ℝ) ≤ 0.02*L d*N n d) :
    let x := data G S B w d
    deaths (scored G S w j m) B - w*births G S w (scored G S w j m) B ≤
      n*(δ*limitScore d) - N n d*(m x*gapTest j x) := by
  intro x
  have hn := h.hn
  have hd := r.hd
  have hN : 0 < N n d := by unfold N; positivity
  have he : births G S w (scored G S w j m) B = m x * births G S w (probe G S j) B := by
    unfold births scored
    rw [mul_sum]
    exact sum_congr rfl fun _ _ => by unfold x;ring
  have hu : deaths (scored G S w j m) B ≤ m x * deaths (probe G S j) B + n*(δ*limitScore d) := by
    unfold deaths
    rw [mul_sum,← sub_le_iff_le_add',← sum_sub_distrib]
    calc
      _ ≤ ∑ _v ∈ B, δ*limitScore d := by
        refine sum_le_sum fun v hv => ?_
        unfold scored
        rw [← sub_mul]
        have hh := hp _ (data_mem G S (B.erase v) h.hw.le h.hu hn hd)
          _ (data_mem G S B h.hw.le h.hu hn hd) (data_move G S B h.degree hd hn v hv w)
        obtain ⟨hl,hu⟩ := markTest_bounds G S (B.erase v) h.degree j v
        exact mul_le_mul ((le_abs_self _).trans hh) hu hl hδ.le
      _ ≤ _ := by
        rw [sum_const,nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (by simpa using card_le_univ B))
          (by unfold limitScore;positivity)
  have hg : gapTest j x ≤ (w*births G S w (probe G S j) B-deaths (probe G S j) B)/N n d := by
    rw [sub_div,mul_div_right_comm,outflow_exact G S B w j hj]
    exact sub_le_sub (probe_birth G S B r hn h.hw.le h.hu h.birth h.ind hB hSB hb j) le_rfl
  rw [he]
  linarith only [hu,mul_le_mul_of_nonneg_left ((le_div_iff₀ hN).mp hg) (hm x)]

end
end Transition.EscapeMarks
#print axioms Transition.EscapeMarks.outflow_exact
#print axioms Transition.EscapeMarks.score_drift
