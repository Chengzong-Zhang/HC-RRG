import Transition.GeometryVacancyFieldTailJensen
import Transition.GeometryVacancyFieldRates
import Transition.GeometryVacancyFieldScale

namespace Transition.Band

noncomputable section
open MeasureTheory Real Finset Vacancy

variable {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω}

/-- The centered-cut and absolute residual estimates give the score estimate
for each of the exterior tests, in the same root measure. -/
theorem root_exterior_test_error (x g row ξ : Ω → ℝ) {d M E H : ℝ} (hd : 0 ≤ d)
    (hx : Integrable x ν)
    (hrow : Integrable (fun ω => x ω * (row ω - M)) ν)
    (hξ : Integrable (fun ω => x ω * ξ ω) ν)
    (he : ∀ᵐ ω ∂ν, x ω * g ω = x ω * (row ω + ξ ω))
    (hcut : |d * ∫ ω, x ω * (row ω - M) ∂ν| ≤ E)
    (hres : d * (∫ ω, |x ω * ξ ω| ∂ν) ≤ H) :
    Integrable (fun ω => x ω * g ω) ν ∧
      |d * (∫ ω, x ω * g ω ∂ν) - (d * ∫ ω, x ω ∂ν) * M| ≤ E + H := by
  have hmean : Integrable (fun ω => M * x ω) ν := hx.const_mul M
  have he' : (fun ω => x ω * (row ω - M) + M * x ω + x ω * ξ ω) =ᵐ[ν]
      (fun ω => x ω * g ω) := by
    filter_upwards [he] with ω hω
    rw [hω]
    ring
  have hsum : Integrable (fun ω => x ω * (row ω - M) + M * x ω) ν := hrow.add hmean
  have hgoal : Integrable (fun ω => x ω * g ω) ν := (hsum.add hξ).congr he'
  have hid : d * (∫ ω, x ω * g ω ∂ν) - (d * ∫ ω, x ω ∂ν) * M =
      d * (∫ ω, x ω * (row ω - M) ∂ν) + d * (∫ ω, x ω * ξ ω ∂ν) := by
    rw [← integral_congr_ae he', integral_add hsum hξ, integral_add hrow hmean,
      integral_const_mul]
    ring
  have habs : |d * ∫ ω, x ω * ξ ω ∂ν| ≤ H := by
    rw [abs_mul, abs_of_nonneg hd]
    have hh : |∫ ω, x ω * ξ ω ∂ν| ≤ ∫ ω, |x ω * ξ ω| ∂ν := by
      simpa only [Real.norm_eq_abs] using
        norm_integral_le_integral_norm (μ := ν) (fun ω => x ω * ξ ω)
    exact (mul_le_mul_of_nonneg_left hh hd).trans hres
  exact ⟨hgoal, by rw [hid]; exact (abs_add_le _ _).trans (add_le_add hcut habs)⟩

/-- The three score bounds finish the Jensen upper bound, its reverse test
bound and the squared L¹ estimate. The two exterior weights have equal mass. -/
theorem root_exterior_J_l1_of_scores (r m : Ω → ℝ) {d l ε : ℝ}
    (hd : 0 < d) (hl : 0 < l)
    (hr : Integrable r ν) (hm : Integrable m ν)
    (hrlog : Integrable (fun ω => r ω * Real.log (l * r ω / m ω)) ν)
    (hmlog : Integrable (fun ω => m ω * Real.log (l * r ω / m ω)) ν)
    (hR : 0 < ∫ ω, r ω ∂ν) (hM : 0 < ∫ ω, m ω ∂ν)
    (hs : ∀ᵐ ω ∂ν, (r ω = 0 ∧ m ω = 0) ∨ (0 < r ω ∧ 0 < m ω)) :
    let R₀ := d * ∫ ω, r ω ∂ν
    let M := d * ∫ ω, m ω ∂ν
    let q := fun ω => r ω / R₀
    let m' := fun ω => M * q ω
    let g := fun ω => Real.log (l * r ω / m ω)
    d * (∫ ω, q ω * g ω ∂ν) ≤ M + ε →
    d * (∫ ω, m' ω * g ω ∂ν) ≤ M^2 + ε →
    M^2 - ε ≤ d * (∫ ω, m ω * g ω ∂ν) →
    (Real.log (l * R₀ / M) ≤ d * (∫ ω, q ω * g ω ∂ν) ∧
      d * (∫ ω, q ω * g ω ∂ν) ≤ M + ε) ∧
    M^2 - ε ≤ M * Real.log (l * R₀ / M) ∧
    (d * ∫ ω, |m' ω - m ω| ∂ν)^2 ≤ 2 * M * ε := by
  intro R₀ M q m' g hq hm' hm₀
  obtain ⟨hJq,hJm⟩ := root_exterior_jensen r m hd hl hr hm hrlog hmlog hR hM hs
  have hL := root_exterior_l1 r m hd hl hr hm hrlog hmlog hR hM hs
  have hu : Integrable (fun ω => m' ω * g ω) ν := by
    apply (hrlog.const_mul (M / R₀)).congr
    filter_upwards [] with ω
    dsimp only [m',q,g]
    ring
  have hdiff : (∫ ω, (m' ω - m ω) * g ω ∂ν) =
      (∫ ω, m' ω * g ω ∂ν) - ∫ ω, m ω * g ω ∂ν := by
    simp_rw [sub_mul]
    exact integral_sub hu hmlog
  change (d * ∫ ω, |m' ω - m ω| ∂ν)^2 ≤ M * (d * ∫ ω, (m' ω - m ω) * g ω ∂ν) at hL
  rw [hdiff] at hL
  refine ⟨⟨hJq,hq⟩,hm₀.trans hJm,hL.trans ?_⟩
  have hM' : 0 ≤ M := mul_nonneg hd.le hM.le
  have herr : d * ((∫ ω, m' ω * g ω ∂ν) - ∫ ω, m ω * g ω ∂ν) ≤ 2 * ε := by
    linarith only [hm',hm₀]
  exact (mul_le_mul_of_nonneg_left herr hM').trans_eq (by ring)

/-- On a low root, clipping the vacancy product changes its logarithm by
at most `2βL`, and only on the exceptional event `cap < R`. -/
theorem Aligned.low_clipped_equation {d : ℕ} {β l τ cap : ℝ} {p : Star d}
    (ha : Aligned l p) (ready : Ready d β) (hl : 0 < l) (hl' : l ≤ 1.05)
    (hτ : τ ≤ power d (-β)) (hp : p.1 ≤ τ) (hcap : trunc d β ≤ cap) :
    let R := ∏ j, (1 - upper τ (p.2 j))
    let A := ∑ j, lower τ (p.2 j)
    |log (l * min cap R / p.1) - A| ≤
      8 * power d (-β) * (L d + A) + (if cap < R then 2 * β * L d else 0) := by
  intro R A
  have he := ha.equation hl
  have hθ : l / (1 + l) < 1 := (div_lt_one (by positivity)).mpr (by linarith)
  have hR' : R ≤ 1 := by
    apply prod_le_one
    · intro j _
      unfold upper
      split
      · exact sub_nonneg.mpr ((he.2.2.1 j).2.1.trans hθ.le)
      · norm_num
    · intro j _
      unfold upper
      split
      · exact sub_le_self _ (he.2.2.1 j).1.le
      · norm_num
  obtain ⟨hR,h₁,h₂⟩ := ha.low_equation ready hl hl' hτ hp
  change 0 < R at hR
  change 0 ≤ log (l * R / p.1) - A at h₁
  change log (l * R / p.1) - A ≤ 8 * power d (-β) * (L d + A) at h₂
  obtain ⟨h₃,h₄⟩ := Field.cap_penalty ready hR hR' hcap
  have hcap' := (rpow_pos_of_pos ready.hp (-2 * β)).trans_le hcap
  have hmin := lt_min hcap' hR
  have hid : log (l * min cap R / p.1) =
      log (l * R / p.1) - (log R - log (min cap R)) := by
    rw [log_div (mul_pos hl hmin).ne' he.1.ne',log_mul hl.ne' hmin.ne',
      log_div (mul_pos hl hR).ne' he.1.ne',log_mul hl.ne' hR.ne']
    ring
  rw [min_comm R cap] at h₃ h₄
  rw [hid,abs_le]
  constructor <;> linarith only [h₁,h₂,h₃,h₄]

/-- The exact residual on the limit has no finite-field mismatch term. -/
theorem tail_clip_budget {d : ℕ} {β X Y Z : ℝ} (r : Ready d β)
    (hX : X ≤ 2 * L d) (hY : Y ≤ 5 * L d^2) (hZ : Z ≤ L d^2) :
    8 * power d (-β) * (L d * X + Y) + 2 * β * L d * power d (-β) * Z ≤
      100 * tiny d β * L d^2 := by
  have hL : 0 < L d := by linarith [r.hL]
  have hD : 0 ≤ power d (-β) := rpow_nonneg r.hp.le _
  have ht := r.ht
  have hS : power d (-β) = tiny d β * tiny d β := by
    unfold tiny power
    rw [← rpow_add r.hp]
    congr 1
    ring
  have hD' : power d (-β) ≤ tiny d β := by
    rw [hS]
    exact mul_le_of_le_one_left ht.le (by linarith [r.negligible])
  have hp : β * L d * power d (-β) ≤ tiny d β := by
    have h : L d * tiny d β ≤ 1 := by simpa [mul_comm] using Field.tiny_product r
    calc
      _ = (β * (L d * tiny d β)) * tiny d β := by rw [hS]; ring
      _ ≤ tiny d β := mul_le_of_le_one_left ht.le
        ((mul_le_of_le_one_left (mul_nonneg hL.le ht.le)
          (by linarith [r.small] : β ≤ 1)).trans h)
  have hA : L d * X + Y ≤ 7 * L d^2 := by
    nlinarith only [mul_le_mul_of_nonneg_left hX hL.le,hY]
  calc
    _ ≤ 8 * power d (-β) * (7 * L d^2) + 2 * β * L d * power d (-β) * L d^2 := by
      exact add_le_add (mul_le_mul_of_nonneg_left hA (by positivity))
        (mul_le_mul_of_nonneg_left hZ (mul_nonneg (mul_nonneg
          (mul_nonneg (by norm_num) r.pos.le) hL.le) hD))
    _ ≤ 100 * tiny d β * L d^2 := by
      nlinarith only [mul_le_mul_of_nonneg_right hD' (sq_nonneg (L d)),
        mul_le_mul_of_nonneg_right hp (sq_nonneg (L d)),mul_nonneg ht.le (sq_nonneg (L d))]

def tailLowRow {V : Type} {d : ℕ} (N : V → Fin d → V) (v : V)
    (p : V → (V → Bool) → ℝ) (τ : ℝ) (ω : V → Bool) : ℝ :=
  ∑ j, lower τ (p (N v j) ω)

def tailClippingIndicator {V : Type} {d : ℕ} (N : V → Fin d → V) (v : V)
    (p : V → (V → Bool) → ℝ) (τ cap : ℝ) (ω : V → Bool) : ℝ :=
  if p v ω ≤ τ ∧ cap < ∏ j, (1 - upper τ (p (N v j) ω)) then 1 else 0

/-- Both score-error terms are evaluated on the same tail field. The only
graph inputs are the centered test and the count of clipped low roots. -/
theorem tail_exterior_score_test {V : Type} {d : ℕ} {N : V → Fin d → V}
    {ν : Measure (V → Bool)} [IsProbabilityMeasure ν] {β l τ cap : ℝ}
    (v : V) (p : V → (V → Bool) → ℝ) (x : (V → Bool) → ℝ)
    (ready : Ready d β) (hl : 0 < l) (hl' : l ≤ 1.05)
    (hτ : τ ≤ power d (-β)) (hcap : trunc d β ≤ cap)
    (hp : ∀ w, TailPosterior N ν w (p w))
    (ha : ∀ᵐ ω ∂ν, Aligned l (p v ω, fun j => p (N v j) ω))
    (hxm : Measurable x)
    (hx : ∀ᵐ ω ∂ν, 0 ≤ x ω ∧ x ω ≤ power d (-β) ∧ (τ < p v ω → x ω = 0))
    (hX : (d:ℝ) * ∫ ω, x ω ∂ν ≤ 2 * L d) :
    let m := fun ω => lower τ (p v ω)
    let M := (d:ℝ) * ∫ ω, m ω ∂ν
    let A := tailLowRow N v p τ
    let g := fun ω => log (l * lowExteriorWeight N v p τ cap ω / m ω)
    |(d:ℝ) * (∫ ω, x ω * A ω ∂ν) - ((d:ℝ) * ∫ ω, x ω ∂ν) * M| ≤
        4004 * tiny d β * L d^2 →
    (d:ℝ) * ∫ ω, tailClippingIndicator N v p τ cap ω ∂ν ≤ L d^2 →
    M ≤ 2 * L d → Integrable x ν ∧ Integrable (fun ω => x ω * g ω) ν ∧
    |(d:ℝ) * (∫ ω, x ω * g ω ∂ν) - ((d:ℝ) * ∫ ω, x ω ∂ν) * M| ≤
      4104 * tiny d β * L d^2 := by
  intro m M A g hcut hclip hM
  let D := power d (-β)
  let R : (V → Bool) → ℝ := fun ω => ∏ j, (1 - upper τ (p (N v j) ω))
  let χ := tailClippingIndicator N v p τ cap
  let ξ : (V → Bool) → ℝ := fun ω => g ω - A ω
  have hD : 0 ≤ D := rpow_nonneg ready.hp.le _
  have hL : 0 ≤ L d := by linarith [ready.hL]
  have hpmeas (w : V) : Measurable (p w) := ((hp w).1 0).mono (outside_sub _) le_rfl
  have hup (w : V) : Measurable (fun ω => upper τ (p w ω)) :=
    (hpmeas w).ite (measurableSet_lt measurable_const (hpmeas w)) measurable_const
  have hlo (w : V) : Measurable (fun ω => lower τ (p w ω)) :=
    measurable_const.ite (measurableSet_lt measurable_const (hpmeas w)) (hpmeas w)
  have hRm : Measurable R := Finset.measurable_prod _ fun j _ => measurable_const.sub (hup (N v j))
  have hAm : Measurable A := Finset.measurable_sum _ fun j _ => hlo (N v j)
  have hχm : Measurable χ := measurable_const.ite
    ((measurableSet_le (hpmeas v) measurable_const).inter (measurableSet_lt measurable_const hRm))
    measurable_const
  have hgm : Measurable g := measurable_log.comp ((measurable_const.mul
    (measurable_const.ite (measurableSet_lt measurable_const (hpmeas v))
      (measurable_const.min hRm))).div (hlo v))
  have hξm : Measurable ξ := hgm.sub hAm
  have hA : ∀ᵐ ω ∂ν, 0 ≤ A ω ∧ A ω ≤ d := by
    filter_upwards [ha] with ω hω
    have hn := (hω.equation hl).2.2.1
    have hf (j : Fin d) : 0 ≤ lower τ (p (N v j) ω) ∧ lower τ (p (N v j) ω) ≤ 1 := by
      have h1 : l / (1 + l) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
      unfold lower
      split
      · norm_num
      · exact ⟨(hn j).1.le,(hn j).2.1.trans h1⟩
    refine ⟨sum_nonneg (fun j _ => (hf j).1),?_⟩
    simpa using (sum_le_sum (s := univ) (fun j (_ : j ∈ univ) => (hf j).2))
  have hχ (ω) : 0 ≤ χ ω ∧ χ ω ≤ 1 := by unfold χ tailClippingIndicator; split <;> norm_num
  have bounded {y : (V → Bool) → ℝ} (hy : Measurable y) {B : ℝ}
      (hh : ∀ᵐ ω ∂ν, 0 ≤ y ω ∧ y ω ≤ B) : Integrable y ν := by
    apply (integrable_const (μ := ν) B).mono' hy.aestronglyMeasurable
    exact hh.mono fun _ h => by simpa [Real.norm_eq_abs,abs_of_nonneg h.1] using h.2
  have hxI : Integrable x ν := bounded hxm (hx.mono fun _ h => ⟨h.1,h.2.1⟩)
  have hAI : Integrable (fun ω => x ω * A ω) ν := bounded (hxm.mul hAm) (B := D * d) (by
    filter_upwards [hx,hA] with ω hy hz
    exact ⟨mul_nonneg hy.1 hz.1,mul_le_mul hy.2.1 hz.2 hz.1 hD⟩)
  have hχI : Integrable χ ν := bounded hχm (Filter.Eventually.of_forall hχ)
  have hcenter : Integrable (fun ω => x ω * (A ω - M)) ν := by
    simp_rw [mul_sub,mul_comm _ M]
    exact hAI.sub (hxI.const_mul M)
  have hcut' : |(d:ℝ) * ∫ ω, x ω * (A ω - M) ∂ν| ≤ 4004 * tiny d β * L d^2 := by
    simp_rw [mul_sub,mul_comm _ M]
    rw [integral_sub hAI (hxI.const_mul M),integral_const_mul]
    convert hcut using 2
    ring
  have hpoint : ∀ᵐ ω ∂ν, |x ω * ξ ω| ≤
      8 * D * (L d * x ω + x ω * A ω) + (2 * β * L d * D) * χ ω := by
    filter_upwards [ha,hx,hA] with ω he hω hAn
    by_cases hlow : p v ω ≤ τ
    · have hh := he.low_clipped_equation ready hl hl' hτ hlow hcap
      change |log (l * min cap (R ω) / p v ω) - A ω| ≤
        8 * D * (L d + A ω) + (if cap < R ω then 2 * β * L d else 0) at hh
      have heq : ξ ω = log (l * min cap (R ω) / p v ω) - A ω := by
        simp [ξ,g,m,lowExteriorWeight,lower,not_lt.mpr hlow,R]
      have hχe : χ ω = (if cap < R ω then 1 else 0) := by
        simp [χ,tailClippingIndicator,hlow,R]
      rw [abs_mul,abs_of_nonneg hω.1,heq,hχe]
      apply (mul_le_mul_of_nonneg_left hh hω.1).trans
      by_cases hclipω : cap < R ω
      · simp only [hclipω,if_true,mul_one]
        nlinarith only [mul_le_mul_of_nonneg_right hω.2.1
          (mul_nonneg (mul_nonneg (show (0:ℝ) ≤ 2 by norm_num) ready.pos.le) hL)]
      · simp only [hclipω,if_false,mul_zero,add_zero]
        exact le_of_eq (by ring)
    · rw [hω.2.2 (lt_of_not_ge hlow)]
      simp [χ,tailClippingIndicator,hlow]
  have hRHS : Integrable (fun ω =>
      8 * D * (L d * x ω + x ω * A ω) + (2 * β * L d * D) * χ ω) ν :=
    (((hxI.const_mul (L d)).add hAI).const_mul (8 * D)).add (hχI.const_mul (2 * β * L d * D))
  have hξI : Integrable (fun ω => x ω * ξ ω) ν := hRHS.mono'
    (hxm.mul hξm).aestronglyMeasurable (by simpa only [Real.norm_eq_abs] using hpoint)
  have hres : (d:ℝ) * (∫ ω, |x ω * ξ ω| ∂ν) ≤ 100 * tiny d β * L d^2 := by
    have hh := mul_le_mul_of_nonneg_left (integral_mono_ae hξI.abs hRHS hpoint) ready.hp.le
    have hsum : Integrable (fun ω => L d * x ω + x ω * A ω) ν := (hxI.const_mul (L d)).add hAI
    have hsum' : Integrable (fun ω => 8 * D * (L d * x ω + x ω * A ω)) ν := hsum.const_mul _
    have hχI' : Integrable (fun ω => (2 * β * L d * D) * χ ω) ν := hχI.const_mul _
    rw [integral_add hsum' hχI',integral_const_mul,integral_const_mul,
      integral_add (hxI.const_mul (L d)) hAI,integral_const_mul] at hh
    have hxmass : 0 ≤ (d:ℝ) * ∫ ω, x ω ∂ν :=
      mul_nonneg ready.hp.le (integral_nonneg_of_ae (hx.mono fun _ h => h.1))
    have hMmass : 0 ≤ M := by
      refine mul_nonneg ready.hp.le (integral_nonneg_of_ae (ha.mono fun ω h => ?_))
      unfold m lower
      split
      · exact le_rfl
      · exact (h.equation hl).1.le
    have hrowmass : (d:ℝ) * ∫ ω, x ω * A ω ∂ν ≤ 5 * L d^2 := by
      have hc := (abs_le.mp hcut).2
      nlinarith only [hc,mul_le_mul hX hM hMmass (by positivity),
        mul_le_mul_of_nonneg_right ready.negligible (sq_nonneg (L d))]
    refine hh.trans ?_
    convert tail_clip_budget ready hX hrowmass hclip using 1
    ring
  have heq : ∀ᵐ ω ∂ν, x ω * g ω = x ω * (A ω + ξ ω) :=
    Filter.Eventually.of_forall fun ω => by unfold ξ; ring
  obtain ⟨hi,he⟩ := root_exterior_test_error x g A ξ ready.hp.le hxI hcenter hξI heq hcut' hres
  exact ⟨hxI,hi,he.trans_eq (by ring)⟩

/-- The numerical bounds in `cr:J` and `cr:l1` on the cubic-scale
exterior field, with actual centered tests and an actual clipping count. -/
theorem tail_exterior_J_l1_of_cut {V : Type} {d : ℕ} {N : V → Fin d → V}
    {ν : Measure (V → Bool)} [IsProbabilityMeasure ν] {β l τ cap : ℝ}
    (v : V) (p : V → (V → Bool) → ℝ) (wide : Field.Wide d β)
    (hl : 0 < l) (hl' : l ≤ 1.05) (hτ : τ ≤ power d (-β))
    (hcap : trunc d β ≤ cap)
    (hp : ∀ w, TailPosterior N ν w (p w))
    (ha : ∀ᵐ ω ∂ν, Aligned l (p v ω, fun j => p (N v j) ω)) :
    let r := lowExteriorWeight N v p τ cap
    let m := fun ω => lower τ (p v ω)
    let R₀ := (d:ℝ) * ∫ ω, r ω ∂ν
    let M := (d:ℝ) * ∫ ω, m ω ∂ν
    let q := fun ω => r ω / R₀
    let m' := fun ω => M * q ω
    let A := tailLowRow N v p τ
    let g := fun ω => log (l * r ω / m ω)
    0 < R₀ → 0 < M → M ≤ 2 * L d → 2 * L d * cap ≤ power d (-β) * R₀ →
    (∀ x, x = q ∨ x = m' ∨ x = m →
      |(d:ℝ) * (∫ ω, x ω * A ω ∂ν) - ((d:ℝ) * ∫ ω, x ω ∂ν) * M| ≤
        4004 * tiny d β * L d^2) →
    (d:ℝ) * ∫ ω, tailClippingIndicator N v p τ cap ω ∂ν ≤ L d^2 →
    (log (l * R₀ / M) ≤ (d:ℝ) * (∫ ω, q ω * g ω ∂ν) ∧
      (d:ℝ) * (∫ ω, q ω * g ω ∂ν) ≤ M + 4104 * tiny d β * L d^2) ∧
    M^2 - 4104 * tiny d β * L d^2 ≤ M * log (l * R₀ / M) ∧
    (d:ℝ) * ∫ ω, |m' ω - m ω| ∂ν ≤ power d (-β/5) := by
  intro r m R₀ M q m' A g hR₀ hM hMbox hnorm hcut hclip
  have ready := wide.toReady
  have hcap' : 0 < cap := (rpow_pos_of_pos ready.hp (-2 * β)).trans_le hcap
  have hpmeas (w : V) : Measurable (p w) := ((hp w).1 0).mono (outside_sub _) le_rfl
  have hRm : Measurable (fun ω => ∏ j, (1 - upper τ (p (N v j) ω))) :=
    Finset.measurable_prod _ fun j _ => measurable_const.sub ((hpmeas (N v j)).ite
      (measurableSet_lt measurable_const (hpmeas (N v j))) measurable_const)
  have hrm : Measurable r := measurable_const.ite (measurableSet_lt measurable_const (hpmeas v))
    (measurable_const.min hRm)
  have hmm : Measurable m := measurable_const.ite (measurableSet_lt measurable_const (hpmeas v)) (hpmeas v)
  have hqm : Measurable q := hrm.div_const R₀
  have hm'm : Measurable m' := measurable_const.mul hqm
  have hweights : ∀ᵐ ω ∂ν, (r ω = 0 ∧ m ω = 0) ∨
      (0 < r ω ∧ r ω ≤ cap ∧ 0 < m ω ∧ m ω ≤ power d (-β)) := by
    filter_upwards [ha] with ω he
    by_cases hh : τ < p v ω
    · exact Or.inl (by simp [r,m,lowExteriorWeight,lower,hh])
    · have hlow := le_of_not_gt hh
      have hprod := (he.low_equation ready hl hl' hτ hlow).1
      refine Or.inr ⟨?_,?_,?_,?_⟩
      · simpa only [r,lowExteriorWeight,if_neg hh] using lt_min hcap' hprod
      · simp only [r,lowExteriorWeight,if_neg hh]
        exact min_le_left _ _
      · simpa only [m,lower,if_neg hh] using (he.equation hl).1
      · simpa only [m,lower,if_neg hh] using hlow.trans hτ
  have hbox : ∀ x, x = q ∨ x = m' ∨ x = m →
      Measurable x ∧ ∀ᵐ ω ∂ν, 0 ≤ x ω ∧ x ω ≤ power d (-β) ∧ (τ < p v ω → x ω = 0) := by
    intro x hx
    refine ⟨?_,?_⟩
    · rcases hx with rfl|rfl|rfl
      · exact hqm
      · exact hm'm
      · exact hmm
    · filter_upwards [hweights] with ω hw
      have ht : 0 ≤ r ω ∧ r ω ≤ cap ∧ 0 ≤ m ω ∧ m ω ≤ power d (-β) := by
        rcases hw with ⟨hr,hm⟩|⟨hr,hr',hm,hm'⟩
        · rw [hr,hm]
          exact ⟨le_rfl,hcap'.le,le_rfl,rpow_nonneg ready.hp.le _⟩
        · exact ⟨hr.le,hr',hm.le,hm'⟩
      have hq₀ : 0 ≤ q ω := div_nonneg ht.1 hR₀.le
      have hq₁ : 2 * L d * q ω ≤ power d (-β) := by
        change 2 * L d * (r ω / R₀) ≤ _
        rw [← mul_div_assoc,(div_le_iff₀ hR₀)]
        exact (mul_le_mul_of_nonneg_left ht.2.1 (by linarith [ready.hL])).trans hnorm
      have hzero : τ < p v ω → r ω = 0 ∧ m ω = 0 := fun hh =>
        by simp [r,m,lowExteriorWeight,lower,hh]
      rcases hx with rfl|rfl|rfl
      · exact ⟨hq₀,((le_mul_of_one_le_left hq₀ (by linarith [ready.hL])).trans hq₁),
          fun hh => by simp [q,(hzero hh).1]⟩
      · exact ⟨mul_nonneg hM.le hq₀,(mul_le_mul_of_nonneg_right hMbox hq₀).trans hq₁,
          fun hh => by simp [m',q,(hzero hh).1]⟩
      · exact ⟨ht.2.2.1,ht.2.2.2,fun hh => (hzero hh).2⟩
  have hqm₁ : (d:ℝ) * ∫ ω, q ω ∂ν = 1 := by
    unfold q
    simp_rw [div_eq_inv_mul,integral_const_mul,mul_left_comm (d:ℝ)]
    change R₀⁻¹ * R₀ = 1
    exact inv_mul_cancel₀ hR₀.ne'
  have hm'm₁ : (d:ℝ) * ∫ ω, m' ω ∂ν = M := by
    unfold m'
    rw [integral_const_mul,mul_left_comm,hqm₁,mul_one]
  have htest (x : (V → Bool) → ℝ) (hx : x = q ∨ x = m' ∨ x = m) := by
    obtain ⟨hmx,hbx⟩ := hbox x hx
    have hX : (d:ℝ) * ∫ ω, x ω ∂ν ≤ 2 * L d := by
      rcases hx with rfl|rfl|rfl
      · rw [hqm₁]; linarith [ready.hL]
      · exact hm'm₁.le.trans hMbox
      · exact hMbox
    exact tail_exterior_score_test v p x ready hl hl' hτ hcap hp ha hmx hbx hX (hcut x hx) hclip hMbox
  obtain ⟨hqI,hqlog,hqtest⟩ := htest q (Or.inl rfl)
  obtain ⟨_,_,hm'test⟩ := htest m' (Or.inr (Or.inl rfl))
  obtain ⟨hmI,hmlog,hmtest⟩ := htest m (Or.inr (Or.inr rfl))
  have hrq (ω) : R₀ * q ω = r ω := by
    unfold q
    field_simp [hR₀.ne']
  have hrI : Integrable r ν := (hqI.const_mul R₀).congr (Filter.Eventually.of_forall hrq)
  have hrlog : Integrable (fun ω => r ω * g ω) ν := by
    apply (hqlog.const_mul R₀).congr
    filter_upwards [] with ω
    rw [← mul_assoc,hrq]
  have hs : ∀ᵐ ω ∂ν, (r ω = 0 ∧ m ω = 0) ∨ (0 < r ω ∧ 0 < m ω) :=
    hweights.mono fun _ hh => hh.imp id fun hh => ⟨hh.1,hh.2.2.1⟩
  change |(d:ℝ) * (∫ ω, q ω * g ω ∂ν) - ((d:ℝ) * ∫ ω, q ω ∂ν) * M| ≤ _ at hqtest
  change |(d:ℝ) * (∫ ω, m' ω * g ω ∂ν) - ((d:ℝ) * ∫ ω, m' ω ∂ν) * M| ≤ _ at hm'test
  change |(d:ℝ) * (∫ ω, m ω * g ω ∂ν) - M * M| ≤ _ at hmtest
  rw [hqm₁,one_mul] at hqtest
  rw [hm'm₁] at hm'test
  let ε := 4104 * tiny d β * L d^2
  have hqscore : (d:ℝ) * (∫ ω, q ω * g ω ∂ν) ≤ M + ε := by
    unfold ε
    linarith only [(abs_le.mp hqtest).2]
  have hm'score : (d:ℝ) * (∫ ω, m' ω * g ω ∂ν) ≤ M^2 + ε := by
    unfold ε
    nlinarith only [(abs_le.mp hm'test).2]
  have hmscore : M^2 - ε ≤ (d:ℝ) * (∫ ω, m ω * g ω ∂ν) := by
    unfold ε
    nlinarith only [(abs_le.mp hmtest).1]
  have hh := root_exterior_J_l1_of_scores r m (ε := ε)
    ready.hp hl hrI hmI hrlog hmlog
    (pos_of_mul_pos_right hR₀ ready.hp.le) (pos_of_mul_pos_right hM ready.hp.le) hs
    hqscore hm'score hmscore
  exact ⟨hh.1,hh.2.1,le_of_sq_le_sq (hh.2.2.trans (wide.l1_error hMbox))
    (rpow_nonneg ready.hp.le _)⟩

end
end Transition.Band

#print axioms Transition.Band.root_exterior_test_error
#print axioms Transition.Band.root_exterior_J_l1_of_scores
#print axioms Transition.Band.Aligned.low_clipped_equation
#print axioms Transition.Band.tail_clip_budget
#print axioms Transition.Band.tail_exterior_score_test
#print axioms Transition.Band.tail_exterior_J_l1_of_cut
