import Mathlib.Topology.MetricSpace.HausdorffDistance
import Transition.EscapeAlmostSure
import Transition.EscapeTestFlow

namespace Transition.EscapeMarks
open Classical Real Finset Filter P8Hardcore
noncomputable section
set_option maxHeartbeats 2200000
variable {n d : ℕ} {G : Graph n} {S : Finset (Fin n)} {w : ℝ}

def edgeCost (d : ℕ) (M : ℝ) := (1+2*d)*(M*limitScore d)

def rowAverage (G : Graph n) (S : Finset (Fin n)) (w : ℝ) (f : State G → ℝ)
    (F : Row d → ℝ) :=
  mean (law G w) (fun X => f X^2 * F (data G S (X.val \ S) w d))

theorem scored_young [NeZero n] (r : SharpDegree d) (h : FlowData d G S w)
    (j : Probe d) (hj : j ≠ some none) {m : Row d → ℝ} (hm : ∀ x, 0 ≤ m x)
    {M : ℝ} (hM : 0 < M) (hM' : ∀ x ∈ rows d, |m x| ≤ M)
    {t : ℝ} (ht : 0 < t) (hp : SmallMove d n m t) (f : State G → ℝ)
    (hf : normSq (law G w) f = 1)
    (hs : ∀ X, f X ≠ 0 → ((X.val \ S).card:ℝ) ≤ 0.02*L d*N n d) :
    2*t*rowAverage G S w f (fun x => m x*gapTest j x) ≤
      d * edgeCost d M * (dirichlet (law G w) (heatBath G w) f * (1+w) + 4.1*t^2)
        + 2*t^2*d*limitScore d := by
  have hn : (0:ℝ) < n := Nat.cast_pos.mpr h.hn
  have hd : (0:ℝ) < d := Nat.cast_pos.mpr r.hd
  have hw := h.hw
  let F := scoreFlow G S w (scored G S w j m) hw.le
  let C := edgeCost d M
  have hc : 0 < C := by unfold C edgeCost limitScore;positivity
  have hb : ∀ i X, |F i X| ≤ C :=
    score_flow_bound G S w _ hw.le h.hu (by unfold limitScore;positivity)
      (fun U v => score_bound U r h j hM' v) h.degree
  let Y := fun i X => F i X/C
  have hY (i) (X : State G) : |Y i X| ≤ 1 := by
    rw [show Y i X = F i X/C from rfl,abs_div,abs_of_pos hc]
    exact (div_le_one hc).mpr (hb i X)
  have hsum (X : State G) :
      (∑ i, signedEdge G w Y i X)*C = ∑ i, signedEdge G w F i X := by
    rw [sum_mul]
    refine sum_congr rfl fun i _ => ?_
    unfold signedEdge Y
    split_ifs <;> field_simp
  let E := mean (law G w) (fun X => f X^2 * ∑ i, signedEdge G w Y i X)
  let A := rowAverage G S w f (fun x => m x * gapTest j x)
  have he : E*C ≤ (n:ℝ)*(t*limitScore d) - N n d*A := by
    have h1 : E*C ≤ normSq (law G w) f * (n*(t*limitScore d)) - N n d*A := by
      unfold E A rowAverage normSq mean
      rw [sum_mul,sum_mul,mul_sum,← sum_sub_distrib]
      refine sum_le_sum fun X _ => ?_
      by_cases hx : f X = 0
      · simp [hx]
      have h' := score_drift (X.val \ S) r h j hj hm ht hp
        (X.property.mono fun _ h => (mem_sdiff.mp h).1)
        (disjoint_left.mpr fun _ hi hv => (mem_sdiff.mp hv).2 hi) (hs X hx)
      have he' := score_flow_sum G S w (scored G S w j m) hw.le h.ind X
      rw [mul_assoc,mul_assoc,hsum]
      have hh := mul_le_mul_of_nonneg_left (le_trans he'.le h')
        (mul_nonneg (show 0 ≤ law G w X from (hardCore_pos G _ (fun _ => hw) X).le)
          (sq_nonneg (f X)))
      dsimp only [F]
      linarith only [hh]
    simpa only [hf,one_mul] using h1
  have hy := edge_young G w f Y hw h.hu hY (-t)
  rw [hf,mul_one] at hy
  change 2*(-t)*E ≤ _ at hy
  have hdiri : dirichlet (law G w) (heatBath G w) f =
      birthEnergy G (fun _ => w) f / ((Fintype.card (Fin n):ℝ)*(1+w)) := by
    refine Eq.trans (congrArg (fun S => @dirichlet _ S (law G w) (heatBath G w) f)
      (Small.stateFintype_eq G)) ?_
    exact dirichlet_heatBath G w hw f
  rw [Fintype.card_fin,eq_div_iff (by positivity)] at hdiri
  rw [← hdiri] at hy
  have hy' := mul_le_mul_of_nonneg_right hy hc.le
  have hu := mul_le_mul_of_nonpos_left he (show 2*(-t) ≤ 0 by linarith)
  have hw' := mul_le_mul_of_nonneg_left hu hd.le
  have hw'' := mul_le_mul_of_nonneg_left hy' hd.le
  have hN : (d:ℝ) * N n d = n := by unfold N;field_simp
  apply le_of_mul_le_mul_left _ hn
  change (n:ℝ)*(2*t*A) ≤ n*(d*C*(dirichlet (law G w) (heatBath G w) f*(1+w)+4.1*t^2)+2*t^2*d*limitScore d)
  linarith only [hw',hw'',congrArg (fun z => 2*t*z*A) hN]

end
end Transition.EscapeMarks
#print axioms Transition.EscapeMarks.scored_young

namespace Transition.EscapeMarks
open Classical Real Finset Filter P8Hardcore MeasureTheory
open scoped Topology
noncomputable section
set_option maxHeartbeats 1600000

variable {d : ℕ} {n : ℕ → ℕ} {G : ∀ i, Graph (n i)}
  {S : ∀ i, Finset (Fin (n i))} {w : ℕ → ℝ} {f : ∀ i, State (G i) → ℝ}

theorem row_bound {g : Row d → ℝ} (hg : Continuous g) :
    ∃ M : ℝ, 0 < M ∧ ∀ x ∈ rows d, |g x| ≤ M := by
  have hc : IsCompact (rows d) := isCompact_Icc
  obtain ⟨M,hM⟩ := hc.bddAbove_image hg.abs.continuousOn
  exact ⟨max M 1,lt_of_lt_of_le zero_lt_one (le_max_right _ _),
    fun x hx => le_trans (hM (Set.mem_image_of_mem _ hx)) (le_max_left _ _)⟩

/-- Weak convergence against bounded continuous tests on the displayed
scalar coordinates, with the limiting law on the common compact box. -/
def RowLimit (d : ℕ) (G : ∀ i, Graph (n i)) (S : ∀ i, Finset (Fin (n i))) (w : ℕ → ℝ)
    (f : ∀ i, State (G i) → ℝ) (μ : Measure (Row d)) :=
  (∀ᵐ x ∂μ, x ∈ rows d) ∧
    ∀ g : Row d → ℝ, Continuous g → (∃ M : ℝ, ∀ x, |g x| ≤ M) →
      Tendsto (fun i => rowAverage (G i) (S i) (w i) (f i) g) atTop (𝓝 (∫ x, g x ∂μ))

theorem RowLimit.test {μ : Measure (Row d)} (hl : RowLimit d G S w f μ)
    (r : SharpDegree d) (hh : ∀ i, FlowData d (G i) (S i) (w i))
    {g : Row d → ℝ} (hg : Continuous g) :
    Tendsto (fun i => rowAverage (G i) (S i) (w i) (f i) g) atTop (𝓝 (∫ x, g x ∂μ)) := by
  obtain ⟨M,hM,hb⟩ := row_bound hg
  let F (x : Row d) := min M (max (-M) (g x))
  have hF : Continuous F := continuous_const.min (continuous_const.max hg)
  have he (x : Row d) (hx : x ∈ rows d) : F x = g x := by
    obtain ⟨ha,hc⟩ := abs_le.mp (hb x hx)
    exact (congrArg (min M) (max_eq_right ha)).trans (min_eq_right hc)
  have ht := hl.2 F hF ⟨M,fun x => abs_le.mpr
    ⟨le_min (by linarith) (le_max_left _ _),min_le_left _ _⟩⟩
  have hi : (∫ x, F x ∂μ) = ∫ x, g x ∂μ := integral_congr_ae (hl.1.mono he)
  rw [hi] at ht
  refine ht.congr fun i => ?_
  unfold rowAverage P8Hardcore.mean
  exact sum_congr rfl fun X _ =>
    congrArg (fun z => law (G i) (w i) X * (f i X^2 * z))
      (he _ (data_mem (G i) (S i) (X.val \ S i) (hh i).hw.le (hh i).hu (hh i).hn r.hd))

/-- R2 Appendix A, (escape-a) and (escape-x). No assumption on the
tilted configurations being conditionally independent is made. The graph
input is only the marked birth estimate, not the escape lower bound. -/
theorem escape_balance_limit {μ : Measure (Row d)} [IsProbabilityMeasure μ]
    (r : SharpDegree d) (hn : Tendsto n atTop atTop)
    (hh : ∀ i, FlowData d (G i) (S i) (w i))
    {z : ℝ} (hw : Tendsto w atTop (𝓝 z))
    (hf : ∀ i, normSq (law (G i) (w i)) (f i) = 1)
    (hs : ∀ i X, f i X ≠ 0 →
      ((X.val \ S i).card:ℝ) ≤ 0.02*L d*N (n i) d)
    (hD : Tendsto (fun i => dirichlet (law (G i) (w i)) (heatBath (G i) (w i)) (f i))
      atTop (𝓝 0))
    (hl : RowLimit d G S w f μ) :
    ∀ᵐ x ∂μ, Balance x := by
  apply balance_of_tests r.ks.1 hl.1
  intro j hj m hm hm'
  obtain ⟨M,hM,hM'⟩ := row_bound hm
  let A := ∫ x, m x * gapTest j x ∂μ
  have ht (t : ℝ) (ht : 0 < t) :
      2*t*A ≤ d*edgeCost d M*(4.1*t^2)+2*t^2*d*limitScore d := by
    have hL := (hl.test r hh (hm.mul (gap_continuous j))).const_mul (2*t)
    have hR := (((hD.mul (hw.const_add 1)).add_const (4.1*t^2)).const_mul
      ((d:ℝ)*edgeCost d M)).add_const (2*t^2*d*limitScore d)
    simp only [zero_mul,zero_add] at hR
    refine le_of_tendsto_of_tendsto hL hR ?_
    filter_upwards [hn.eventually (smallMove_eventually hm ht)] with i hi
    letI : NeZero (n i) := ⟨(hh i).hn.ne'⟩
    exact scored_young r (hh i) j hj hm' hM hM' ht hi (f i) (hf i) (hs i)
  let C := d*edgeCost d M*4.1+2*d*limitScore d
  have hlim : Tendsto (fun k : ℕ => C*(1/((k:ℝ)+1))) atTop (𝓝 0) := by
    simpa using tendsto_one_div_add_atTop_nhds_zero_nat.const_mul C
  have ha : 2*A ≤ 0 := by
    refine ge_of_tendsto hlim (Eventually.of_forall fun k => ?_)
    have hk : 0 < 1/((k:ℝ)+1) := by positivity
    apply le_of_mul_le_mul_left _ hk
    unfold C
    linarith only [ht _ hk]
  change A ≤ 0
  linarith only [ha]

/-- The compact support follows from weak convergence and the finite rows.
In particular the only limiting hypothesis needed below is convergence of
the actual f²-tilted expectations on bounded continuous scalar tests. -/
theorem weak_row_limit {μ : Measure (Row d)} [IsProbabilityMeasure μ]
    (r : SharpDegree d) (hh : ∀ i, FlowData d (G i) (S i) (w i))
    (hl : ∀ g : Row d → ℝ, Continuous g → (∃ M : ℝ, ∀ x, |g x| ≤ M) →
      Tendsto (fun i => rowAverage (G i) (S i) (w i) (f i) g) atTop (𝓝 (∫ x, g x ∂μ))) :
    RowLimit d G S w f μ := by
  refine ⟨?_,hl⟩
  let g (x : Row d) := min 1 (Metric.infDist x (rows d))
  have hc : Continuous g := continuous_const.min (Metric.continuous_infDist_pt _)
  have hp (x : Row d) : 0 ≤ g x := le_min zero_le_one Metric.infDist_nonneg
  have hb (x : Row d) : |g x| ≤ 1 := by rw [abs_of_nonneg (hp x)];exact min_le_left _ _
  have ht := hl g hc ⟨1,hb⟩
  have hz : (∫ x, g x ∂μ) = 0 := by
    refine tendsto_nhds_unique ht (tendsto_const_nhds.congr fun i => ?_)
    symm
    unfold rowAverage P8Hardcore.mean
    refine Finset.sum_eq_zero fun X _ => ?_
    have hX := data_mem (G i) (S i) (X.val \ S i) (hh i).hw.le (hh i).hu (hh i).hn r.hd
    simp [g,Metric.infDist_zero_of_mem hX]
  have hi : Integrable g μ := (integrable_const (1:ℝ)).mono' hc.aestronglyMeasurable
    (Eventually.of_forall fun x => by rw [Real.norm_eq_abs];exact hb x)
  have hne : (rows d).Nonempty :=
    ⟨_,data_mem (G 0) (S 0) ∅ (hh 0).hw.le (hh 0).hu (hh 0).hn r.hd⟩
  have hs : IsClosed (rows d) := isClosed_Icc
  filter_upwards [(integral_eq_zero_iff_of_nonneg hp hi).mp hz] with x hx
  rw [hs.mem_iff_infDist_zero hne]
  change min 1 (Metric.infDist x (rows d)) = 0 at hx
  exact le_antisymm (le_of_not_gt fun h => (lt_min zero_lt_one h).ne' hx) Metric.infDist_nonneg

/-- Uniform high probability version of the two displayed limit inequalities.
The graph event precedes all sequences, eigenvalue-independent test functions,
anchor choices and activity tilts, even outside the escape window. -/
def EscapeBalance : Prop :=
  ∀ᶠ d : ℕ in atTop, ∃ E, WithHighProbabilityDegree d E ∧
    ∀ (n : ℕ → ℕ) (G : ∀ i, Graph (n i)) (S : ∀ i, Finset (Fin (n i)))
      (w : ℕ → ℝ) (z : ℝ) (f : ∀ i, State (G i) → ℝ)
      (μ : Measure (Row d)), IsProbabilityMeasure μ →
      Tendsto n atTop atTop → (∀ i, 0 < n i) → (∀ i, E (n i) (G i)) →
      (∀ i v, ((G i).neighborSet v).ncard = d) →
      (∀ i, (G i).IsIndepSet (S i : Set (Fin (n i)))) →
      Tendsto w atTop (𝓝 z) → (∀ i, 0 < w i ∧ w i ≤ 1.05) →
      (∀ i, normSq (law (G i) (w i)) (f i) = 1) →
      (∀ i X, f i X ≠ 0 → ((X.val \ S i).card:ℝ) ≤ 0.02*L d*N (n i) d) →
      Tendsto (fun i => dirichlet (law (G i) (w i)) (heatBath (G i) (w i)) (f i))
        atTop (𝓝 0) →
      (∀ g : Row d → ℝ, Continuous g → (∃ M : ℝ, ∀ x, |g x| ≤ M) →
        Tendsto (fun i => rowAverage (G i) (S i) (w i) (f i) g) atTop (𝓝 (∫ x, g x ∂μ))) →
      ∀ᵐ x ∂μ, Balance x

theorem escape_balance_proved : EscapeBalance := by
  filter_upwards [sharp_degree,birth_conclusion_proved] with d r h
  refine ⟨BirthConclusion d,h,?_⟩
  intro n G S w z f μ hμ hn hn' he hreg hS hw hw' hf hs hD hl
  have hh (i : ℕ) : FlowData d (G i) (S i) (w i) :=
    ⟨hn' i,(hw' i).1,(hw' i).2,fun v => (hreg i v).le,he i,hS i⟩
  exact escape_balance_limit r hn hh hw hf hs hD (weak_row_limit r hh hl)

end
end Transition.EscapeMarks
#print axioms Transition.EscapeMarks.RowLimit.test
#print axioms Transition.EscapeMarks.escape_balance_limit
#print axioms Transition.EscapeMarks.weak_row_limit
#print axioms Transition.EscapeMarks.escape_balance_proved
