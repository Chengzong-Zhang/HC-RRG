import HC_RRGResponseEnvelope
import HC_RRGResponseSpectrum
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

namespace HC_RRG.Response

open Classical Filter Finset MeasureTheory Set intervalIntegral
open scoped Topology

noncomputable section

structure Networks where
  size : ℕ → ℕ
  size_ge_two : ∀ n, 2 ≤ size n
  graph : ∀ n, SimpleGraph (Fin (size n))
  connected : ∀ n, (graph n).Connected
  mass : ∀ n, ℝ → Fin (size n) → ℝ
  conductance : ∀ n, ℝ → EdgeIndex (graph n) → ℝ

def Networks.spectralGap (R : Networks) (n : ℕ) (t : ℝ) : ℝ :=
  gap (R.graph n) (R.mass n t) (R.conductance n t)

def Networks.ResponseRate (R : Networks) (N : ℕ → ℝ) (n : ℕ) (t : ℝ)
    (f : Fin (R.size n) → ℝ) : ℝ :=
  rate (N n) (R.graph n) (R.mass n) (R.conductance n) t f

def Networks.Minimizer (R : Networks) (n : ℕ) (t : ℝ) (f : Fin (R.size n) → ℝ) : Prop :=
  Nonconstant f ∧ rayleigh (R.graph n) (R.mass n t) (R.conductance n t) f = R.spectralGap n t

theorem lipschitzOn_Icc_of_deriv {B : ℝ} {C : NNReal} {f : ℝ → ℝ}
    (hcont : ContinuousOn f (Icc 0 B))
    (hdiff : ∀ t ∈ Ioo 0 B, DifferentiableAt ℝ f t)
    (hbound : ∀ t ∈ Ioo 0 B, |deriv f t| ≤ C) :
    LipschitzOnWith C f (Icc 0 B) := by
  have hpair {x y : ℝ} (hx : x ∈ Icc 0 B) (hy : y ∈ Icc 0 B) (hxy : x < y) :
      dist (f x) (f y) ≤ (C : ℝ) * dist x y := by
    have hs : Icc x y ⊆ Icc 0 B := Icc_subset_Icc hx.1 hy.2
    have ho : Ioo x y ⊆ Ioo 0 B := Ioo_subset_Ioo hx.1 hy.2
    obtain ⟨t, ht, he⟩ := exists_deriv_eq_slope f hxy (hcont.mono hs)
      (fun z hz => (hdiff z (ho hz)).differentiableWithinAt)
    have hh := hbound t (ho ht)
    rw [he, abs_div, abs_of_pos (sub_pos.mpr hxy), div_le_iff₀ (sub_pos.mpr hxy)] at hh
    rw [dist_comm (f x) (f y), dist_comm x y, Real.dist_eq, Real.dist_eq,
      abs_of_pos (sub_pos.mpr hxy)]
    exact hh
  apply LipschitzOnWith.of_dist_le_mul
  intro x hx y hy
  rcases lt_trichotomy x y with hlt | rfl | hgt
  · exact hpair hx hy hlt
  · simp
  · simpa only [dist_comm y x, dist_comm (f y) (f x)] using hpair hy hx hgt

private theorem trial_continuousOn {V : Type} [Fintype V] [LinearOrder V]
    {B N : ℝ} {G : SimpleGraph V} (hG : G.Connected)
    {m : ℝ → V → ℝ} {c : ℝ → EdgeIndex G → ℝ}
    (hm : ∀ t ∈ Icc 0 B, ∀ i, 0 < m t i) (hc : ∀ t ∈ Icc 0 B, ∀ e, 0 < c t e)
    (hcm : ∀ i, ContinuousOn (fun t => m t i) (Icc 0 B))
    (hcc : ∀ e, ContinuousOn (fun t => c t e) (Icc 0 B))
    {f : V → ℝ} (hf : Nonconstant f) :
    ContinuousOn (fun t => trialLog N G (m t) (c t) f) (Icc 0 B) := by
  letI : Nonempty V := hG.nonempty
  have hcenter : ContinuousOn (fun t => center (m t) f) (Icc 0 B) := by
    unfold center
    apply ContinuousOn.div
    · exact continuousOn_finset_sum _ fun i _ => (hcm i).mul continuousOn_const
    · exact continuousOn_finset_sum _ fun i _ => hcm i
    · exact fun t ht => (sum_pos (fun i _ => hm t ht i) univ_nonempty).ne'
  have hspread : ContinuousOn (fun t => spread (m t) f) (Icc 0 B) := by
    unfold spread
    exact continuousOn_finset_sum _ fun i _ =>
      (hcm i).mul ((continuousOn_const.sub hcenter).pow 2)
  have henergy : ContinuousOn (fun t => energy Subtype.val (c t) f) (Icc 0 B) := by
    unfold energy
    exact continuousOn_finset_sum _ fun e _ => (hcc e).mul continuousOn_const
  exact ((hspread.log fun t ht => (spread_pos (hm t ht) hf).ne').sub
    (henergy.log fun t ht => (energy_pos hG (hc t ht) hf).ne')).div_const N

/-- Hexagon Proposition H.1. Interior differentiability and endpoint continuity
suffice for the stated C¹ assumption. The conclusion has a single error sequence
which works on the entire parameter interval. -/
theorem reversibleFormsResponse (R : Networks) {B : ℝ} (hB : 0 ≤ B)
    (N : ℕ → ℝ) (hN : ∀ n, 0 < N n) (hNlarge : Tendsto N atTop atTop) (C : NNReal)
    (hm : ∀ n t, t ∈ Icc 0 B → ∀ i, 0 < R.mass n t i)
    (hc : ∀ n t, t ∈ Icc 0 B → ∀ e, 0 < R.conductance n t e)
    (hcm : ∀ n i, ContinuousOn (fun t => R.mass n t i) (Icc 0 B))
    (hcc : ∀ n e, ContinuousOn (fun t => R.conductance n t e) (Icc 0 B))
    (hdm : ∀ n t, t ∈ Ioo 0 B → ∀ i, DifferentiableAt ℝ (fun u => R.mass n u i) t)
    (hdc : ∀ n t, t ∈ Ioo 0 B → ∀ e, DifferentiableAt ℝ (fun u => R.conductance n u e) t)
    (hmRate : ∀ n t, t ∈ Ioo 0 B → ∀ i,
      |deriv (fun u => Real.log (R.mass n u i)) t| ≤ C * N n)
    (hcRate : ∀ n t, t ∈ Ioo 0 B → ∀ e,
      |deriv (fun u => Real.log (R.conductance n u e)) t| ≤ C * N n)
    (hinitial : Tendsto (fun n => max (Real.log (1 / R.spectralGap n 0)) 0 / N n) atTop (𝓝 0))
    (w : ℝ → ℝ) (hw : 0 ≤ᵐ[volume.restrict (Ioc 0 B)] w) (hwi : IntegrableOn w (Ioc 0 B))
    (hresp : ∀ᵐ t ∂volume.restrict (Ioc 0 B), ∀ φ : ℕ → ℕ, StrictMono φ →
      Tendsto (fun k => R.spectralGap (φ k) t) atTop (𝓝 0) →
      ∀ f : ∀ k, Fin (R.size (φ k)) → ℝ, (∀ k, R.Minimizer (φ k) t (f k)) →
        limsup (fun k => R.ResponseRate N (φ k) t (f k)) atTop ≤ w t) :
    ∃ err : ℕ → ℝ, Tendsto err atTop (𝓝 0) ∧ ∀ n b, b ∈ Icc 0 B →
      max (Real.log (1 / R.spectralGap n b)) 0 / N n ≤ (∫ t in Ioc 0 b, w t) + err n := by
  let J₀ (n : ℕ) (t : ℝ) := normalizedLog (N n) (R.graph n) (R.mass n t) (R.conductance n t)
  let Q (n : ℕ) (f : Fin (R.size n) → ℝ) (t : ℝ) :=
    trialLog (N n) (R.graph n) (R.mass n t) (R.conductance n t) f
  let clamp (t : ℝ) := max (min t B) 0
  have hcI (t : ℝ) : clamp t ∈ Icc 0 B :=
    ⟨le_max_right _ _, max_le (min_le_right _ _) hB⟩
  have hcEq {t : ℝ} (ht : t ∈ Icc 0 B) : clamp t = t := by
    unfold clamp
    rw [min_eq_left ht.2, max_eq_left ht.1]
  have hcLip : LipschitzWith 1 clamp := (LipschitzWith.id.min_const _).max_const _
  let J (n : ℕ) (t : ℝ) := J₀ n (clamp t)
  have hJE (n : ℕ) {t : ℝ} (ht : t ∈ Icc 0 B) : J n t = J₀ n t :=
    congrArg (J₀ n) (hcEq ht)
  have hmin (n : ℕ) (t : ℝ) (ht : t ∈ Icc 0 B) :
      ∃ f, R.Minimizer n t f ∧ ∀ g, Nonconstant g →
        R.spectralGap n t ≤ rayleigh (R.graph n) (R.mass n t) (R.conductance n t) g := by
    letI : Nontrivial (Fin (R.size n)) := Fin.nontrivial_iff_two_le.mpr (R.size_ge_two n)
    obtain ⟨f, hf, he, hg⟩ := gap_attained (R.graph n) (R.connected n) (hm n t ht)
      (c := R.conductance n t)
    exact ⟨f, ⟨hf, he⟩, hg⟩
  have hpos (n : ℕ) (t : ℝ) (ht : t ∈ Icc 0 B) : 0 < R.spectralGap n t := by
    obtain ⟨f, hf, _⟩ := hmin n t ht
    rw [← hf.2]
    exact div_pos (energy_pos (R.connected n) (hc n t ht) hf.1) (spread_pos (hm n t ht) hf.1)
  have hDom (n : ℕ) (t : ℝ) (ht : t ∈ Icc 0 B) (f : Fin (R.size n) → ℝ)
      (hf : Nonconstant f) : Q n f t ≤ J₀ n t := by
    obtain ⟨_, _, hAll⟩ := hmin n t ht
    unfold Q J₀ normalizedLog
    rw [trialLog_eq _ (R.connected n) (hm n t ht) (hc n t ht) hf]
    apply div_le_div_of_nonneg_right _ (hN n).le
    have hq : 0 < rayleigh (R.graph n) (R.mass n t) (R.conductance n t) f :=
      div_pos (energy_pos (R.connected n) (hc n t ht) hf) (spread_pos (hm n t ht) hf)
    exact Real.log_le_log (one_div_pos.mpr hq)
      (one_div_le_one_div_of_le (hpos n t ht) (hAll f hf))
  have hAtt (n : ℕ) (t : ℝ) (ht : t ∈ Icc 0 B) (f : Fin (R.size n) → ℝ)
      (hf : R.Minimizer n t f) : Q n f t = J₀ n t := by
    unfold Q J₀ normalizedLog
    rw [trialLog_eq _ (R.connected n) (hm n t ht) (hc n t ht) hf.1, hf.2]
    rfl
  have hQd (n : ℕ) (f : Fin (R.size n) → ℝ) (hf : Nonconstant f) (t : ℝ)
      (ht : t ∈ Ioo 0 B) : HasDerivAt (Q n f) (R.ResponseRate N n t f) t := by
    have ht' : t ∈ Icc 0 B := Ioo_subset_Icc_self ht
    exact trialLog_hasDerivAt _ (R.connected n) (hm n t ht') (hc n t ht')
      (hdm n t ht) (hdc n t ht) hf
  have hRate (n : ℕ) (f : Fin (R.size n) → ℝ) (hf : Nonconstant f) (t : ℝ)
      (ht : t ∈ Ioo 0 B) : |R.ResponseRate N n t f| ≤ (↑(2 * C) : ℝ) := by
    have ht' : t ∈ Icc 0 B := Ioo_subset_Icc_self ht
    simpa using rate_bound (hN n) (R.graph n) (R.connected n) (hm n t ht') (hc n t ht')
      (hmRate n t ht) (hcRate n t ht) hf
  have hJL (n : ℕ) : LipschitzWith (2 * C) (J n) := by
    have hL : LipschitzOnWith (2 * C) (J₀ n) (Icc 0 B) := by
      refine envelope_lipschitzOn (Q := Q n) ?_ (hDom n) ?_
      · intro f hf
        exact lipschitzOn_Icc_of_deriv
          (trial_continuousOn (R.connected n) (hm n) (hc n) (hcm n) (hcc n) hf)
          (fun t ht => (hQd n f hf t ht).differentiableAt)
          (fun t ht => by rw [(hQd n f hf t ht).deriv]; exact hRate n f hf t ht)
      · intro t ht
        obtain ⟨f, hf, _⟩ := hmin n t ht
        exact ⟨f, hf.1, hAtt n t ht f hf⟩
    apply LipschitzWith.of_dist_le_mul
    intro x y
    exact (hL.dist_le_mul _ (hcI x) _ (hcI y)).trans
      (by simpa only [NNReal.coe_one, one_mul] using
        mul_le_mul_of_nonneg_left (hcLip.dist_le_mul x y) (by positivity : 0 ≤ ((2 * C : NNReal) : ℝ)))
  have hfLog (n : ℕ) {t : ℝ} (ht : t ∈ Icc 0 B) :
      Real.exp (-(N n * J n t)) = R.spectralGap n t := by
    rw [hJE n ht]
    change Real.exp (-(N n * (Real.log (1 / R.spectralGap n t) / N n))) = _
    rw [← mul_div_assoc, mul_div_cancel_left₀ _ (hN n).ne',
      one_div, Real.log_inv, neg_neg, Real.exp_log (hpos n t ht)]
  have hNorm (n : ℕ) {t : ℝ} (ht : t ∈ Icc 0 B) :
      max (J n t) 0 = max (Real.log (1 / R.spectralGap n t)) 0 / N n := by
    rw [hJE n ht]
    change max (Real.log (1 / R.spectralGap n t) / N n) 0 = _
    by_cases h : 0 ≤ Real.log (1 / R.spectralGap n t)
    · rw [max_eq_left (div_nonneg h (hN n).le), max_eq_left h]
    · have hh := (le_of_not_ge h)
      rw [max_eq_right (div_nonpos_of_nonpos_of_nonneg hh (hN n).le), max_eq_right hh, zero_div]
  have hzero : Tendsto (fun n => max (J n 0) 0) atTop (𝓝 0) :=
    hinitial.congr (fun n => (hNorm n ⟨le_rfl, hB⟩).symm)
  have hInterior : ∀ᵐ t ∂volume.restrict (Ioc 0 B), t ∈ Ioo 0 B := by
    rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]
    exact ae_restrict_mem measurableSet_Ioo
  have hdiff : ∀ᵐ t ∂volume.restrict (Ioc 0 B), ∀ n, DifferentiableAt ℝ (J n) t :=
    ae_all_iff.mpr fun n => ae_restrict_of_ae (hJL n).ae_differentiableAt_real
  have hresp' : ∀ᵐ t ∂volume.restrict (Ioc 0 B), ∀ φ : ℕ → ℕ, StrictMono φ →
      Tendsto (fun k => Real.exp (-(N (φ k) * J (φ k) t))) atTop (𝓝 0) →
      ∀ ε > 0, ∀ᶠ k in atTop, deriv (J (φ k)) t < w t + ε := by
    filter_upwards [hInterior, hdiff, hresp] with t ht htDiff htResp
    intro φ hφ hφg ε hε
    have ht' : t ∈ Icc 0 B := Ioo_subset_Icc_self ht
    choose f hf _ using fun k => hmin (φ k) t ht'
    have hLim := htResp φ hφ (hφg.congr fun k => hfLog (φ k) ht') f hf
    have hBd := isBoundedUnder_of_eventually_le (f := atTop)
      (Eventually.of_forall fun k => (le_abs_self _).trans (hRate (φ k) (f k) (hf k).1 t ht))
    have hDeriv (k : ℕ) : deriv (J (φ k)) t = R.ResponseRate N (φ k) t (f k) := by
      apply deriv_of_contact (htDiff _) (hQd (φ k) (f k) (hf k).1 t ht)
        ((hJE (φ k) ht').trans (hAtt (φ k) t ht' (f k) (hf k)).symm)
      filter_upwards [isOpen_Ioo.mem_nhds ht] with u hu
      have huu : u ∈ Icc 0 B := Ioo_subset_Icc_self hu
      exact (hDom _ u huu _ (hf k).1).trans_eq (hJE _ huu).symm
    exact (eventually_lt_add_pos_of_limsup_le hBd hLim hε).mono fun k hk => (hDeriv k) ▸ hk
  let cut (n : ℕ) := (N n) ^ (- (1 / 2 : ℝ))
  have hcut : Tendsto cut atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop (y := 1 / 2) (by norm_num)).comp hNlarge
  have hscale : Tendsto (fun n => N n * cut n) atTop atTop := by
    have he (n : ℕ) : (N n) ^ (1 / 2 : ℝ) = N n * cut n := by
      calc
        _ = (N n) ^ ((1 : ℝ) + -(1 / 2)) := by norm_num
        _ = _ := by rw [Real.rpow_add (hN n), Real.rpow_one]
    exact ((tendsto_rpow_atTop (y := 1 / 2) (by norm_num)).comp hNlarge).congr he
  obtain ⟨err, hErr, hcmp⟩ := logGap_response_envelope hN
    (fun n => Real.rpow_nonneg (hN n).le _) hcut hscale J hJL hzero w hwi hw hresp'
  exact ⟨err, hErr, fun n b hb => by
    rw [← hNorm n hb]
    exact hcmp n b hb⟩

end
end HC_RRG.Response

#print axioms HC_RRG.Response.reversibleFormsResponse
