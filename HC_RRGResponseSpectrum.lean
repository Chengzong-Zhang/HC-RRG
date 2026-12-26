import HC_RRGResponseNetwork
import Mathlib.Analysis.Calculus.MeanValue

namespace HC_RRG.Response

open Classical Filter Finset Set
open scoped Topology

noncomputable section

variable {V : Type} [Fintype V] [LinearOrder V]

def gap (G : SimpleGraph V) (m : V → ℝ) (c : EdgeIndex G → ℝ) : ℝ :=
  sInf (rayleigh G m c '' {f | Nonconstant f})

theorem gap_attained (G : SimpleGraph V) (hG : G.Connected) [Nontrivial V]
    {m : V → ℝ} {c : EdgeIndex G → ℝ} (hm : ∀ i, 0 < m i) :
    ∃ f : V → ℝ, Nonconstant f ∧ rayleigh G m c f = gap G m c ∧
      ∀ g : V → ℝ, Nonconstant g → gap G m c ≤ rayleigh G m c g := by
  obtain ⟨f, hf, hmin⟩ := exists_rayleigh_min G hG m c hm
  have hlower : ∀ x ∈ rayleigh G m c '' {g | Nonconstant g}, rayleigh G m c f ≤ x := by
    rintro _ ⟨g, hg, rfl⟩
    exact hmin g hg
  have hmem : rayleigh G m c f ∈ rayleigh G m c '' {g | Nonconstant g} :=
    ⟨f, hf, rfl⟩
  have he : rayleigh G m c f = gap G m c :=
    le_antisymm (le_csInf ⟨_, hmem⟩ hlower) (csInf_le ⟨_, hlower⟩ hmem)
  exact ⟨f, hf, he, fun g hg => he ▸ hmin g hg⟩

def normalizedLog (N : ℝ) (G : SimpleGraph V) (m : V → ℝ) (c : EdgeIndex G → ℝ) : ℝ :=
  Real.log (1 / gap G m c) / N

def trialLog (N : ℝ) (G : SimpleGraph V) (m : V → ℝ) (c : EdgeIndex G → ℝ)
    (f : V → ℝ) : ℝ :=
  (Real.log (spread m f) - Real.log (energy Subtype.val c f)) / N

theorem trialLog_eq {N : ℝ} (G : SimpleGraph V) (hG : G.Connected) {m : V → ℝ}
    {c : EdgeIndex G → ℝ} (hm : ∀ i, 0 < m i) (hc : ∀ e, 0 < c e)
    {f : V → ℝ} (hf : Nonconstant f) :
    trialLog N G m c f = Real.log (1 / rayleigh G m c f) / N := by
  have hs := spread_pos hm hf
  have he := energy_pos hG hc hf
  rw [trialLog, rayleigh, one_div, inv_div, Real.log_div hs.ne' he.ne']

/-- The response of the inverse Rayleigh quotient at a fixed test function. -/
def rate (N : ℝ) (G : SimpleGraph V) (m : ℝ → V → ℝ) (c : ℝ → EdgeIndex G → ℝ)
    (t : ℝ) (f : V → ℝ) : ℝ :=
  ((∑ i, (m t i * (f i - center (m t) f) ^ 2) * deriv (fun u => Real.log (m u i)) t) /
      spread (m t) f -
    (∑ e, (c t e * (f e.val.1 - f e.val.2) ^ 2) * deriv (fun u => Real.log (c u e)) t) /
      energy Subtype.val (c t) f) / N

theorem trialLog_hasDerivAt {N : ℝ} (G : SimpleGraph V) (hG : G.Connected)
    {m : ℝ → V → ℝ} {c : ℝ → EdgeIndex G → ℝ} {t : ℝ}
    (hm : ∀ i, 0 < m t i) (hc : ∀ e, 0 < c t e)
    (hdm : ∀ i, DifferentiableAt ℝ (fun u => m u i) t)
    (hdc : ∀ e, DifferentiableAt ℝ (fun u => c u e) t)
    {f : V → ℝ} (hf : Nonconstant f) :
    HasDerivAt (fun u => trialLog N G (m u) (c u) f) (rate N G m c t f) t := by
  letI : Nonempty V := hG.nonempty
  have hM : 0 < ∑ i, m t i := sum_pos (fun i _ => hm i) univ_nonempty
  have he := energy_pos hG hc hf
  have hs := spread_pos hm hf
  have hm' (i : V) :
      HasDerivAt (fun u => m u i) (m t i * deriv (fun u => Real.log (m u i)) t) t := by
    rw [((hdm i).hasDerivAt.log (hm i).ne').deriv, ← mul_div_assoc,
      mul_div_cancel_left₀ _ (hm i).ne']
    exact (hdm i).hasDerivAt
  have hc' (e : EdgeIndex G) :
      HasDerivAt (fun u => c u e) (c t e * deriv (fun u => Real.log (c u e)) t) t := by
    rw [((hdc e).hasDerivAt.log (hc e).ne').deriv, ← mul_div_assoc,
      mul_div_cancel_left₀ _ (hc e).ne']
    exact (hdc e).hasDerivAt
  exact ((log_spread_hasDerivAt m f hM.ne' hs hm').sub
    (log_energy_hasDerivAt Subtype.val c f he hc')).div_const N

theorem rate_bound {N A : ℝ} (hN : 0 < N) (G : SimpleGraph V) (hG : G.Connected)
    {m : ℝ → V → ℝ} {c : ℝ → EdgeIndex G → ℝ} {t : ℝ}
    (hm : ∀ i, 0 < m t i) (hc : ∀ e, 0 < c t e)
    (hdm : ∀ i, |deriv (fun u => Real.log (m u i)) t| ≤ A * N)
    (hdc : ∀ e, |deriv (fun u => Real.log (c u e)) t| ≤ A * N)
    {f : V → ℝ} (hf : Nonconstant f) :
    |rate N G m c t f| ≤ 2 * A := by
  have ha := abs_weighted_average_le (fun i => m t i * (f i - center (m t) f) ^ 2) _
    (fun i => mul_nonneg (hm i).le (sq_nonneg _)) (spread_pos hm hf) hdm
  have hb := abs_weighted_average_le (fun e : EdgeIndex G =>
    c t e * (f e.val.1 - f e.val.2) ^ 2) _
      (fun e => mul_nonneg (hc e).le (sq_nonneg _)) (energy_pos hG hc hf) hdc
  unfold rate spread energy at *
  rw [abs_div, abs_of_pos hN, div_le_iff₀ hN]
  exact (abs_sub _ _).trans (by linarith only [ha, hb])

omit [Fintype V] [LinearOrder V] in
theorem envelope_lipschitzOn {I : Set ℝ} {A : NNReal} {J : ℝ → ℝ}
    {Q : (V → ℝ) → ℝ → ℝ}
    (hLip : ∀ f : V → ℝ, Nonconstant f → LipschitzOnWith A (Q f) I)
    (hDom : ∀ t ∈ I, ∀ f : V → ℝ, Nonconstant f → Q f t ≤ J t)
    (hAttain : ∀ t ∈ I, ∃ f : V → ℝ, Nonconstant f ∧ Q f t = J t) :
    LipschitzOnWith A J I := by
  apply LipschitzOnWith.of_dist_le_mul
  intro x hx y hy
  rw [Real.dist_eq, abs_sub_le_iff]
  constructor
  · obtain ⟨f, hf, hfx⟩ := hAttain x hx
    have h := (hLip f hf).dist_le_mul x hx y hy
    rw [Real.dist_eq] at h
    linarith only [h, le_abs_self (Q f x - Q f y), hDom y hy f hf, hfx]
  · obtain ⟨f, hf, hfy⟩ := hAttain y hy
    have h := (hLip f hf).dist_le_mul y hy x hx
    rw [Real.dist_eq, dist_comm y x] at h
    linarith only [h, le_abs_self (Q f y - Q f x), hDom x hx f hf, hfy]

end
end HC_RRG.Response

#print axioms HC_RRG.Response.gap_attained
#print axioms HC_RRG.Response.trialLog_hasDerivAt
#print axioms HC_RRG.Response.rate_bound
