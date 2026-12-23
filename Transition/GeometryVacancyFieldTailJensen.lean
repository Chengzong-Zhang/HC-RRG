import Transition.GeometryVacancyFieldTailSemantic
import Transition.GeometryVacancyFieldEntropy

/-! Jensen comparisons in §6 on the actual root probability space.
The low-occupation weights may vanish on the high set. -/
namespace Transition.Band
noncomputable section
open Real MeasureTheory

theorem root_log_ratio_ge {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω}
    (r m : Ω → ℝ) {l : ℝ} (hl : 0 < l)
    (hr : Integrable r ν) (hm : Integrable m ν)
    (hlog : Integrable (fun x => r x * log (l*r x/m x)) ν)
    (hR : 0 < ∫ x, r x ∂ν) (hM : 0 < ∫ x, m x ∂ν)
    (hs : ∀ᵐ x ∂ν, 0 ≤ r x ∧ 0 ≤ m x ∧ (0 < r x → 0 < m x)) :
    log (l*(∫ x, r x ∂ν)/(∫ x, m x ∂ν)) ≤
      (∫ x, r x * log (l*r x/m x) ∂ν) / (∫ x, r x ∂ν) := by
  let R := ∫ x, r x ∂ν
  let M := ∫ x, m x ∂ν
  let C := log (l*R/M)
  have hpt : ∀ᵐ x ∂ν, r x - (R/M)*m x ≤ r x*log (l*r x/m x) - C*r x := by
    filter_upwards [hs] with x hx
    rcases eq_or_lt_of_le hx.1 with hzero|hxR
    · rw [← hzero,zero_mul,mul_zero,sub_zero]
      exact sub_nonpos.mpr (mul_nonneg (div_nonneg hR.le hM.le) hx.2.1)
    · have hxM := hx.2.2 hxR
      have h := log_le_sub_one_of_pos (div_pos (mul_pos hR hxM) (mul_pos hM hxR))
      have hlogs : log (R*m x/(M*r x)) = C-log (l*r x/m x) := by
        unfold C
        rw [log_div (mul_pos hR hxM).ne' (mul_pos hM hxR).ne',
          log_div (mul_pos hl hR).ne' hM.ne',
          log_div (mul_pos hl hxR).ne' hxM.ne',
          log_mul hR.ne' hxM.ne', log_mul hM.ne' hxR.ne',
          log_mul hl.ne' hR.ne', log_mul hl.ne' hxR.ne']
        ring
      rw [hlogs] at h
      have he : r x*(R*m x/(M*r x)-1) = (R/M)*m x-r x := by
        field_simp [hM.ne',hxR.ne']
        ring
      have hh := mul_le_mul_of_nonneg_left h hxR.le
      rw [he] at hh
      linarith
  have h₁ := hr.sub (hm.const_mul (R/M))
  have h₂ := hlog.sub (hr.const_mul C)
  have hh := integral_mono_ae h₁ h₂ hpt
  change (∫ x, r x - (R/M)*m x ∂ν) ≤
    ∫ x, r x*log (l*r x/m x) - C*r x ∂ν at hh
  rw [integral_sub hr (hm.const_mul (R/M)),integral_const_mul,
    integral_sub hlog (hr.const_mul C),integral_const_mul] at hh
  change R-R/M*M ≤ _-C*R at hh
  rw [div_mul_cancel₀ _ hM.ne',sub_self] at hh
  exact (le_div_iff₀ hR).mpr (by linarith)

theorem root_log_ratio_le {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω}
    (r m : Ω → ℝ) {l : ℝ} (hl : 0 < l)
    (hr : Integrable r ν) (hm : Integrable m ν)
    (hlog : Integrable (fun x => m x * log (l*r x/m x)) ν)
    (hR : 0 < ∫ x, r x ∂ν) (hM : 0 < ∫ x, m x ∂ν)
    (hs : ∀ᵐ x ∂ν, 0 ≤ r x ∧ 0 ≤ m x ∧ (0 < m x → 0 < r x)) :
    (∫ x, m x * log (l*r x/m x) ∂ν) / (∫ x, m x ∂ν) ≤
      log (l*(∫ x, r x ∂ν)/(∫ x, m x ∂ν)) := by
  have hswap : ∀ᵐ x ∂ν, -(m x*log (l*r x/m x)) = m x*log (l⁻¹*m x/r x) := by
    filter_upwards [hs] with x hx
    rcases eq_or_lt_of_le hx.2.1 with hz|hmx
    · rw [← hz,zero_mul,zero_mul,neg_zero]
    · have hrx := hx.2.2 hmx
      rw [log_div (mul_pos (inv_pos.mpr hl) hmx).ne' hrx.ne',
        log_div (mul_pos hl hrx).ne' hmx.ne',log_mul (inv_pos.mpr hl).ne' hmx.ne',
        log_mul hl.ne' hrx.ne',log_inv]
      ring
  have hh := root_log_ratio_ge m r (inv_pos.mpr hl) hm hr (hlog.neg.congr hswap) hM hR
    (hs.mono fun _ hx => ⟨hx.2.1,hx.1,hx.2.2⟩)
  rw [← integral_congr_ae hswap,integral_neg,neg_div] at hh
  have hconstant : log (l⁻¹*(∫ x, m x ∂ν)/(∫ x, r x ∂ν)) =
      -log (l*(∫ x, r x ∂ν)/(∫ x, m x ∂ν)) := by
    rw [log_div (mul_pos (inv_pos.mpr hl) hM).ne' hR.ne',
      log_div (mul_pos hl hR).ne' hM.ne',log_mul (inv_pos.mpr hl).ne' hM.ne',
      log_mul hl.ne' hR.ne',log_inv]
    ring
  rw [hconstant] at hh
  exact neg_le_neg_iff.mp hh

/-- The two Jensen directions in the scaling of the R2 exterior test:
`R₀ = d ⟨r'⟩`, `M = d ⟨m⟩`, and `q' = r'/R₀`. -/
theorem root_exterior_jensen {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω}
    (r m : Ω → ℝ) {d l : ℝ} (hd : 0 < d) (hl : 0 < l)
    (hr : Integrable r ν) (hm : Integrable m ν)
    (hrlog : Integrable (fun x => r x * log (l*r x/m x)) ν)
    (hmlog : Integrable (fun x => m x * log (l*r x/m x)) ν)
    (hR : 0 < ∫ x, r x ∂ν) (hM : 0 < ∫ x, m x ∂ν)
    (hs : ∀ᵐ x ∂ν, (r x = 0 ∧ m x = 0) ∨ (0 < r x ∧ 0 < m x)) :
    let R₀ := d * ∫ x, r x ∂ν
    let M := d * ∫ x, m x ∂ν
    log (l*R₀/M) ≤ d * ∫ x, (r x/R₀)*log (l*r x/m x) ∂ν ∧
      d * (∫ x, m x*log (l*r x/m x) ∂ν) ≤ M * log (l*R₀/M) := by
  intro R₀ M
  have hrcond : ∀ᵐ x ∂ν, 0 ≤ r x ∧ 0 ≤ m x ∧ (0 < r x → 0 < m x) :=
    hs.mono fun x hx => by
      rcases hx with ⟨hr₀,hm₀⟩|⟨hr₁,hm₁⟩
      · exact ⟨hr₀.symm.le,hm₀.symm.le,fun h => (h.ne' hr₀).elim⟩
      · exact ⟨hr₁.le,hm₁.le,fun _ => hm₁⟩
  have hmcond : ∀ᵐ x ∂ν, 0 ≤ r x ∧ 0 ≤ m x ∧ (0 < m x → 0 < r x) :=
    hs.mono fun x hx => by
      rcases hx with ⟨hr₀,hm₀⟩|⟨hr₁,hm₁⟩
      · exact ⟨hr₀.symm.le,hm₀.symm.le,fun h => (h.ne' hm₀).elim⟩
      · exact ⟨hr₁.le,hm₁.le,fun _ => hr₁⟩
  have harg : l*R₀/M = l*(∫ x, r x ∂ν)/(∫ x, m x ∂ν) := by
    unfold R₀ M
    field_simp [hd.ne',hM.ne']
    ring
  have hscale : d * (∫ x, (r x/R₀)*log (l*r x/m x) ∂ν) =
      (∫ x, r x*log (l*r x/m x) ∂ν)/(∫ x, r x ∂ν) := by
    have he (x : Ω) : (r x/R₀)*log (l*r x/m x) =
        R₀⁻¹*(r x*log (l*r x/m x)) := by
      rw [div_eq_mul_inv]
      ring
    simp_rw [he,integral_const_mul]
    unfold R₀
    field_simp [hd.ne',hR.ne']
    ring
  rw [harg,hscale]
  refine ⟨root_log_ratio_ge r m hl hr hm hrlog hR hM hrcond,?_⟩
  have hle := (div_le_iff₀ hM).mp (root_log_ratio_le r m hl hr hm hmlog hR hM hmcond)
  calc
    _ ≤ d * (log (l*(∫ x, r x ∂ν)/(∫ x, m x ∂ν))*(∫ x, m x ∂ν)) :=
      mul_le_mul_of_nonneg_left hle hd.le
    _ = _ := by unfold M; ring

/-- The square-root step in `cr:l1` on a general root law. The common
zero set, where the functions are discarded by the cutoff, contributes zero. -/
theorem root_weighted_l1 {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω}
    (p q : Ω → ℝ) (hp : Integrable p ν) (hq : Integrable q ν)
    (hE : Integrable (fun x => (p x-q x)*log (p x/q x)) ν)
    (hM : 0 < ∫ x, q x ∂ν) (hmass : (∫ x, p x ∂ν) = ∫ x, q x ∂ν)
    (hs : ∀ᵐ x ∂ν, (p x = 0 ∧ q x = 0) ∨ (0 < p x ∧ 0 < q x)) :
    (∫ x, |p x-q x| ∂ν)^2 ≤ (∫ x, q x ∂ν) * ∫ x, (p x-q x)*log (p x/q x) ∂ν := by
  let a := ∫ x, |p x-q x| ∂ν
  let b := ∫ x, q x ∂ν
  let E := ∫ x, (p x-q x)*log (p x/q x) ∂ν
  have hpt : ∀ᵐ x ∂ν, (4*a*b)*|p x-q x| ≤
      a^2*(p x+q x)+(2*b^2)*((p x-q x)*log (p x/q x)) := by
    filter_upwards [hs] with x hx
    rcases hx with ⟨hz₁,hz₂⟩|⟨hx₁,hx₂⟩
    · simp [hz₁,hz₂]
    · have h₁ := Field.entropy_gap hx₁ hx₂
      have h₂ := sq_nonneg (a*(p x+q x)-2*b*|p x-q x|)
      have hv := add_pos hx₁ hx₂
      rw [sub_sq,mul_pow _ |p x-q x|,sq_abs] at h₂
      rw [div_le_iff₀ hv] at h₁
      apply le_of_mul_le_mul_left _ hv
      linarith only [h₂,mul_le_mul_of_nonneg_left h₁ (sq_nonneg b)]
  have h₁ : Integrable (fun x => (4*a*b)*|p x-q x|) ν :=
    (hp.sub hq).abs.const_mul (4*a*b)
  have h₂ : Integrable (fun x => a^2*(p x+q x)) ν := (hp.add hq).const_mul (a^2)
  have h₃ : Integrable (fun x => (2*b^2)*((p x-q x)*log (p x/q x))) ν :=
    hE.const_mul (2*b^2)
  have hh := integral_mono_ae h₁ (h₂.add h₃) hpt
  change (∫ x, (4*a*b)*|p x-q x| ∂ν) ≤
    ∫ x, a^2*(p x+q x)+(2*b^2)*((p x-q x)*log (p x/q x)) ∂ν at hh
  rw [integral_add h₂ h₃,integral_const_mul,integral_const_mul,integral_const_mul,
    integral_add hp hq,hmass] at hh
  change (4*a*b)*a ≤ a^2*(b+b)+(2*b^2)*E at hh
  change a^2 ≤ b*E
  have hc : 0 < 2*b := mul_pos (by norm_num) hM
  apply le_of_mul_le_mul_left _ hc
  nlinarith only [hh]

/-- In the exterior comparison the constant in the logarithm cancels,
since the test density and the low-site mass have the same integral. -/
theorem root_exterior_l1 {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω}
    (r m : Ω → ℝ) {d l : ℝ} (hd : 0 < d) (hl : 0 < l)
    (hr : Integrable r ν) (hm : Integrable m ν)
    (hrlog : Integrable (fun x => r x * log (l*r x/m x)) ν)
    (hmlog : Integrable (fun x => m x * log (l*r x/m x)) ν)
    (hR : 0 < ∫ x, r x ∂ν) (hM : 0 < ∫ x, m x ∂ν)
    (hs : ∀ᵐ x ∂ν, (r x = 0 ∧ m x = 0) ∨ (0 < r x ∧ 0 < m x)) :
    let R₀ := d * ∫ x, r x ∂ν
    let M := d * ∫ x, m x ∂ν
    let m' := fun x => M * (r x / R₀)
    (d * ∫ x, |m' x-m x| ∂ν)^2 ≤
      M * (d * ∫ x, (m' x-m x)*log (l*r x/m x) ∂ν) := by
  intro R₀ M m'
  let k := M/R₀
  let b := log (k/l)
  have hR₀ : 0 < R₀ := mul_pos hd hR
  have hM' : 0 < M := mul_pos hd hM
  have hk : 0 < k := div_pos hM' hR₀
  have hm' (x : Ω) : m' x = k*r x := by unfold m' k; ring
  have hmint : Integrable m' ν := (hr.const_mul k).congr (Filter.Eventually.of_forall fun x => (hm' x).symm)
  have hmass : (∫ x, m' x ∂ν) = ∫ x, m x ∂ν := by
    simp_rw [hm',integral_const_mul]
    unfold k M R₀
    field_simp [hd.ne',hR.ne']
    ring
  have hsp : ∀ᵐ x ∂ν, (m' x = 0 ∧ m x = 0) ∨ (0 < m' x ∧ 0 < m x) :=
    hs.mono fun x hx => hx.imp (fun h => ⟨by rw [hm',h.1,mul_zero],h.2⟩)
      (fun h => ⟨(hm' x).symm ▸ mul_pos hk h.1,h.2⟩)
  have he : (fun x => (m' x-m x)*log (m' x/m x)) =ᵐ[ν]
      (fun x => (m' x-m x)*log (l*r x/m x)+b*(m' x-m x)) := by
    filter_upwards [hs] with x hx
    change (m' x-m x)*log (m' x/m x) =
      (m' x-m x)*log (l*r x/m x)+b*(m' x-m x)
    rcases hx with ⟨hr₀,hm₀⟩|⟨hr₁,hm₁⟩
    · simp [hm',hr₀,hm₀]
    · rw [show log (m' x/m x) = log (l*r x/m x)+b from by
        unfold b
        rw [hm',log_div (mul_pos hk hr₁).ne' hm₁.ne',
          log_div (mul_pos hl hr₁).ne' hm₁.ne',log_div hk.ne' hl.ne',
          log_mul hk.ne' hr₁.ne',log_mul hl.ne' hr₁.ne']
        ring]
      ring
  have htest : Integrable (fun x => (m' x-m x)*log (l*r x/m x)) ν := by
    apply ((hrlog.const_mul k).sub hmlog).congr
    filter_upwards [] with x
    dsimp only [Pi.sub_apply]
    rw [hm']
    ring
  have hlinear : Integrable (fun x => b*(m' x-m x)) ν := (hmint.sub hm).const_mul b
  have hent : Integrable (fun x => (m' x-m x)*log (m' x/m x)) ν :=
    (htest.add hlinear).congr he.symm
  have hcancel : (∫ x, b*(m' x-m x) ∂ν) = 0 := by
    rw [integral_const_mul,integral_sub hmint hm,hmass,sub_self,mul_zero]
  have ha := root_weighted_l1 m' m hmint hm hent hM hmass hsp
  rw [integral_congr_ae he,integral_add htest hlinear,hcancel,add_zero] at ha
  unfold M
  nlinarith only [mul_le_mul_of_nonneg_left ha (sq_nonneg d)]

theorem root_ratio_integrable_of_bounds {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω}
    [IsFiniteMeasure ν] (r m : Ω → ℝ) (hr : Measurable r) (hm : Measurable m)
    {l c : ℝ} (hl : 0 < l) (hc : 0 < c)
    (hs : ∀ᵐ x ∂ν, (r x = 0 ∧ m x = 0) ∨ (r x ∈ Set.Icc c 1 ∧ m x ∈ Set.Icc c 1)) :
    Integrable r ν ∧ Integrable m ν ∧
      Integrable (fun x => r x*log (l*r x/m x)) ν ∧
      Integrable (fun x => m x*log (l*r x/m x)) ν := by
  let g (x : Ω) := log (l*r x/m x)
  let B := max |log (l*c)| |log (l/c)|
  have hg : Measurable g := measurable_log.comp ((measurable_const.mul hr).div hm)
  have hB : 0 ≤ B := (abs_nonneg _).trans (le_max_left _ _)
  have hpoint : ∀ᵐ x ∂ν, |r x| ≤ 1 ∧ |m x| ≤ 1 ∧ |g x| ≤ B := by
    filter_upwards [hs] with x hx
    rcases hx with ⟨hr₀,hm₀⟩|⟨hr₁,hm₁⟩
    · simp [hr₀,hm₀,g,hB]
    · have hmr := hc.trans_le hr₁.1
      have hmm := hc.trans_le hm₁.1
      refine ⟨(abs_of_pos hmr).trans_le hr₁.2,(abs_of_pos hmm).trans_le hm₁.2,?_⟩
      have hlo : l*c ≤ l*r x/m x := by
        apply (le_div_iff₀ hmm).mpr
        exact (mul_le_of_le_one_right (mul_nonneg hl.le hc.le) hm₁.2).trans
          (mul_le_mul_of_nonneg_left hr₁.1 hl.le)
      have hhi : l*r x/m x ≤ l/c := by
        apply (div_le_div_iff₀ hmm hc).mpr
        exact (mul_le_mul_of_nonneg_right (mul_le_of_le_one_right hl.le hr₁.2) hc.le).trans
          (mul_le_mul_of_nonneg_left hm₁.1 hl.le)
      apply abs_le.mpr
      refine ⟨?_,?_⟩
      · exact (neg_le_neg (le_max_left _ _)).trans
          ((neg_abs_le _).trans (log_le_log (mul_pos hl hc) hlo))
      · exact (log_le_log (div_pos (mul_pos hl hmr) hmm) hhi).trans
          ((le_abs_self _).trans (le_max_right _ _))
  have hbound {f : Ω → ℝ} (hf : Measurable f) {b : ℝ} (hb : ∀ᵐ x ∂ν, |f x| ≤ b) :
      Integrable f ν := by
    apply (integrable_const (μ:=ν) b).mono' hf.aestronglyMeasurable
    simpa only [Real.norm_eq_abs] using hb
  refine ⟨hbound hr (hpoint.mono fun _ h => h.1),
    hbound hm (hpoint.mono fun _ h => h.2.1), ?_, ?_⟩
  · apply hbound (hr.mul hg)
    exact hpoint.mono fun _ h => (abs_mul _ _).le.trans
      ((mul_le_mul h.1 h.2.2 (abs_nonneg _) zero_le_one).trans_eq (one_mul _))
  · apply hbound (hm.mul hg)
    exact hpoint.mono fun _ h => (abs_mul _ _).le.trans
      ((mul_le_mul h.2.1 h.2.2 (abs_nonneg _) zero_le_one).trans_eq (one_mul _))

/-- Exterior weight restricted to low roots. A cap of one gives R.
A cap of D² gives the truncated exterior weight used in the other regime. -/
def lowExteriorWeight {V : Type} {d : ℕ} (N : V → Fin d → V) (v : V)
    (p : V → (V → Bool) → ℝ) (τ cap : ℝ) (ω : V → Bool) : ℝ :=
  if τ < p v ω then 0 else min cap (∏ j, (1-upper τ (p (N v j) ω)))

theorem tail_exterior_jensen {V : Type} {d : ℕ} {N : V → Fin d → V}
    {ν : Measure (V → Bool)} [IsProbabilityMeasure ν] {l τ cap : ℝ}
    (v : V) (p : V → (V → Bool) → ℝ) (hl : 0 < l) (hd : 0 < d) (hcap : 0 < cap)
    (hp : ∀ w, TailPosterior N ν w (p w))
    (ha : ∀ᵐ ω ∂ν, Aligned l (p v ω, fun j => p (N v j) ω)) :
    let r := lowExteriorWeight N v p τ cap
    let m := fun ω => lower τ (p v ω)
    let R₀ := (d:ℝ)*(∫ ω, r ω ∂ν)
    let M := (d:ℝ)*(∫ ω, m ω ∂ν)
    0 < R₀ → 0 < M →
    let m' := fun ω => M*(r ω/R₀)
    (log (l*R₀/M) ≤ (d:ℝ)*∫ ω, (r ω/R₀)*log (l*r ω/m ω) ∂ν) ∧
      ((d:ℝ)*(∫ ω, m ω*log (l*r ω/m ω) ∂ν) ≤ M*log (l*R₀/M)) ∧
      ((d:ℝ)*∫ ω, |m' ω-m ω| ∂ν)^2 ≤
        M*((d:ℝ)*∫ ω, (m' ω-m ω)*log (l*r ω/m ω) ∂ν) := by
  intro r m R₀ M hR hM
  have hd' : 0 < (d:ℝ) := Nat.cast_pos.mpr hd
  have hmeas (w : V) : Measurable (p w) := ((hp w).1 0).mono (outside_sub _) le_rfl
  have hprod : Measurable (fun ω : V → Bool => ∏ j, (1-upper τ (p (N v j) ω))) := by
    apply Finset.measurable_prod
    intro j _
    apply measurable_const.sub
    exact (hmeas (N v j)).ite (measurableSet_lt measurable_const (hmeas (N v j))) measurable_const
  have hr : Measurable r := by
    unfold r lowExteriorWeight
    exact measurable_const.ite (measurableSet_lt measurable_const (hmeas v)) (measurable_const.min hprod)
  have hm : Measurable m := by
    unfold m lower
    exact measurable_const.ite (measurableSet_lt measurable_const (hmeas v)) (hmeas v)
  let θ := l/(1+l)
  let c₀ := l/(l+(1+l)^d)
  let c := min c₀ (min cap ((1-θ)^d))
  have hθ : 0 < θ := by unfold θ; positivity
  have hθ' : θ < 1 := (div_lt_one (by positivity)).mpr (by linarith)
  have hc₀ : 0 < c₀ := by unfold c₀; positivity
  have hc : 0 < c := lt_min hc₀ (lt_min hcap (pow_pos (sub_pos.mpr hθ') _))
  have hbounds : ∀ᵐ ω ∂ν, (r ω = 0 ∧ m ω = 0) ∨
      (r ω ∈ Set.Icc c 1 ∧ m ω ∈ Set.Icc c 1) := by
    filter_upwards [ha] with ω hw
    by_cases hτ : τ < p v ω
    · exact Or.inl (by simp [r,m,lowExteriorWeight,lower,hτ])
    · right
      have hu (j : Fin d) : 0 ≤ upper τ (p (N v j) ω) ∧ upper τ (p (N v j) ω) ≤ θ := by
        have h := (hw.equation hl).2.2.1 j
        unfold upper
        split <;> exact ⟨by linarith [h.1],by linarith [h.2.1,hθ.le]⟩
      have hlo : (1-θ)^d ≤ ∏ j, (1-upper τ (p (N v j) ω)) := by
        calc
          _ = ∏ _j : Fin d, (1-θ) := by simp
          _ ≤ _ := Finset.prod_le_prod (fun _ _ => sub_nonneg.mpr hθ'.le)
            (fun j _ => sub_le_sub_left (hu j).2 _)
      have hhi : (∏ j, (1-upper τ (p (N v j) ω))) ≤ 1 :=
        Finset.prod_le_one (fun j _ => sub_nonneg.mpr ((hu j).2.trans hθ'.le))
          (fun j _ => sub_le_self _ (hu j).1)
      have hcp : c ≤ p v ω := (show c ≤ c₀ from min_le_left _ _).trans hw.1
      exact ⟨⟨by simpa [r,lowExteriorWeight,hτ,c] using
        (min_le_min_left cap hlo).trans' (min_le_right c₀ _),by
          simpa [r,lowExteriorWeight,hτ] using (min_le_right cap _).trans hhi⟩,
        ⟨by simpa only [m,lower,if_neg hτ] using hcp,
          by simpa [m,lower,hτ] using hw.2.1.trans hθ'.le⟩⟩
  obtain ⟨hr',hm',hrlog,hmlog⟩ := root_ratio_integrable_of_bounds r m hr hm hl hc hbounds
  have hsp : ∀ᵐ ω ∂ν, (r ω = 0 ∧ m ω = 0) ∨ (0 < r ω ∧ 0 < m ω) :=
    hbounds.mono fun _ h => h.imp id fun h => ⟨hc.trans_le h.1.1,hc.trans_le h.2.1⟩
  have hrmass : 0 < ∫ ω, r ω ∂ν := pos_of_mul_pos_right hR hd'.le
  have hmmass : 0 < ∫ ω, m ω ∂ν := pos_of_mul_pos_right hM hd'.le
  obtain ⟨hleft,hright⟩ := root_exterior_jensen r m hd' hl hr' hm' hrlog hmlog hrmass hmmass hsp
  exact ⟨hleft,hright,root_exterior_l1 r m hd' hl hr' hm' hrlog hmlog hrmass hmmass hsp⟩

end
end Transition.Band

#print axioms Transition.Band.root_log_ratio_ge
#print axioms Transition.Band.root_log_ratio_le
#print axioms Transition.Band.root_exterior_jensen
#print axioms Transition.Band.root_weighted_l1
#print axioms Transition.Band.root_exterior_l1
#print axioms Transition.Band.root_ratio_integrable_of_bounds
#print axioms Transition.Band.tail_exterior_jensen
