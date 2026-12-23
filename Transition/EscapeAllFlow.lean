import Transition.EscapeBalanceSemantic

namespace Transition.EscapeMarks
open Classical Real Finset Filter P8Hardcore MeasureTheory
open scoped Topology
noncomputable section
set_option maxHeartbeats 2300000

variable {n d : ℕ} {s w : ℝ} {G : Graph n} {S : Finset (Fin n)}

def totalGap (x : Row d) := ∑ j, multiplier x j * gapTest j x

theorem total_nonneg (x : Row d) : 0 ≤ totalGap x :=
  sum_nonneg fun j _ => mult_gain x j

theorem total_continuous (d : ℕ) : Continuous (totalGap (d := d)) :=
  continuous_finset_sum _ fun j _ =>
    ((continuous_apply j).comp (multiplier_cont d)).mul (gap_continuous j)

def SmoothScores (d n : ℕ) (t : ℝ) :=
  ∀ x ∈ rows d, ∀ y ∈ rows d, dist x y ≤ d/N n d →
    ∀ j, |multiplier x j - multiplier y j| ≤ t / bound d

theorem all_drift (r : SharpDegree d) (h : FlowData d G S w)
    (B : Finset (Fin n)) (hr : RestConclusion d s n G)
    (hm : ⌊(s-(d:ℝ)^(-0.33:ℝ))*N n d⌋₊ ≤ S.card)
    {t : ℝ} (ht : 0 < t) (hp : SmoothScores d n t)
    (hB : G.IsIndepSet (B : Set (Fin n))) (hSB : Disjoint S B)
    (hb : (B.card:ℝ) ≤ 0.02*L d*N n d) :
    deaths (weighted G S w d) B - w * births G S w (weighted G S w d) B ≤
      n*t - N n d * totalGap (data G S B w d) := by
  let Y := data G S B w d
  let b := t/bound d
  have hN : 0 < N n d := by
    have hn := h.hn
    have hd := r.hd
    unfold N
    positivity
  have shift (v : Fin n) (hv : v ∈ B) :
      weighted G S w d (B.erase v) v ≤
        (∑ j : Probe d, multiplier Y j * probe G S j (B.erase v) v) + t := by
    have hsmall := hp _ (data_mem G S (B.erase v) h.hw.le h.hu h.hn r.hd)
      Y (data_mem G S B h.hw.le h.hu h.hn r.hd)
      (data_move G S B h.degree r.hd h.hn v hv w)
    unfold weighted
    rw [← sub_le_iff_le_add',← sum_sub_distrib]
    calc
      _ ≤ ∑ _ : Probe d, b * limitScore d := by
        refine sum_le_sum fun j _ => ?_
        rw [← sub_mul]
        obtain ⟨h₀,h₁⟩ := markTest_bounds G S (B.erase v) h.degree j v
        exact mul_le_mul ((le_abs_self _).trans (hsmall j)) h₁ h₀
          (div_pos ht (bound_pos d)).le
      _ = _ := by
        rw [sum_const,card_univ,nsmul_eq_mul,mul_left_comm]
        exact div_mul_cancel₀ _ (bound_pos d).ne'
  have hdeath : deaths (weighted G S w d) B ≤
      (∑ j : Probe d, multiplier Y j * deaths (probe G S j) B) + n*t := by
    refine (sum_le_sum shift).trans ?_
    rw [sum_add_distrib,sum_comm,sum_const,nsmul_eq_mul]
    simp only [deaths,mul_sum]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_right
      (Nat.cast_le.mpr (by simpa using card_le_univ B)) ht.le)
  have htest (j : Probe d) :
      N n d * (multiplier Y j * gapTest j Y) ≤
        w*(multiplier Y j*births G S w (probe G S j) B) -
        multiplier Y j*deaths (probe G S j) B := by
    have hg : gapTest j Y ≤ (w*births G S w (probe G S j) B-deaths (probe G S j) B)/N n d := by
      rw [sub_div,mul_div_right_comm]
      exact sub_le_sub (probe_birth G S B r h.hn h.hw.le h.hu h.birth h.ind hB hSB hb j)
        (probe_death G S B r h.hn h.degree hr h.ind hm hSB j w)
    linarith only [mul_le_mul_of_nonneg_left ((le_div_iff₀ hN).mp hg) (mult_bounds Y j).1]
  have hflow := sum_le_sum (s := univ) (fun j _ => htest j)
  rw [← mul_sum,sum_sub_distrib,← mul_sum] at hflow
  rw [weighted_births]
  unfold totalGap
  dsimp only [Y] at hflow hdeath
  linarith only [hflow,hdeath]

theorem all_young [NeZero n] (r : SharpDegree d) (h : FlowData d G S w)
    (hr : RestConclusion d s n G) (hm : ⌊(s-(d:ℝ)^(-0.33:ℝ))*N n d⌋₊ ≤ S.card)
    {t : ℝ} (ht : 0 < t) (hp : SmoothScores d n t) (f : State G → ℝ)
    (hf : normSq (law G w) f = 1)
    (hs : ∀ X, f X ≠ 0 → ((X.val \ S).card:ℝ) ≤ 0.02*L d*N n d) :
    2*t*rowAverage G S w f (totalGap (d := d)) ≤
      d * ((1+2*d)*bound d) * (dirichlet (law G w) (heatBath G w) f * (1+w) + 4.1*t^2)
        + 2*t^2*d := by
  have hn : (0:ℝ) < n := Nat.cast_pos.mpr h.hn
  have hd : (0:ℝ) < d := Nat.cast_pos.mpr r.hd
  have hw := h.hw
  let F := scoreFlow G S w (weighted G S w d) hw.le
  let C := ((1+2*d)*bound d)
  have hc : 0 < C := by have hb := bound_pos d; unfold C; positivity
  have hb : ∀ i X, |F i X| ≤ C :=
    score_flow_bound G S w _ hw.le h.hu (bound_pos d).le
      (fun U v => weighted_bound G S U r h.degree w v) h.degree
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
  let A := rowAverage G S w f (totalGap (d := d))
  have he : E*C ≤ (n:ℝ)*t - N n d*A := by
    have h1 : E*C ≤ normSq (law G w) f * (n*t) - N n d*A := by
      unfold E A rowAverage normSq mean
      rw [sum_mul,sum_mul,mul_sum,← sum_sub_distrib]
      refine sum_le_sum fun X _ => ?_
      by_cases hx : f X = 0
      · simp [hx]
      have h' := all_drift r h (X.val \ S) hr hm ht hp
        (X.property.mono fun _ h => (mem_sdiff.mp h).1)
        (disjoint_left.mpr fun _ hi hv => (mem_sdiff.mp hv).2 hi) (hs X hx)
      have he' := score_flow_sum G S w (weighted G S w d) hw.le h.ind X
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
  change (n:ℝ)*(2*t*A) ≤ n*(d*C*(dirichlet (law G w) (heatBath G w) f*(1+w)+4.1*t^2)+2*t^2*d)
  linarith only [hw',hw'',congrArg (fun z => 2*t*z*A) hN]

end
end Transition.EscapeMarks
#print axioms Transition.EscapeMarks.all_young
