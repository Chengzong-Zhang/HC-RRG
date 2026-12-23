import Transition.GeometryVacancyFieldTailTestBounds
import Transition.GeometryVacancyFieldStarCover
import Transition.GeometryVacancyFineRamp
import Transition.GeometryVacancyFieldDistance

namespace Transition.Band
noncomputable section
open Classical Filter Finset MeasureTheory Real P8Hardcore Vacancy
open scoped Topology

variable {d : ℕ} {Ω : Type} [MeasurableSpace Ω] {ν : Measure Ω} [IsProbabilityMeasure ν]
variable {n : ℕ → ℕ} {G : ∀ k, Graph (n k)} {p : ∀ k, Fin (n k) → ℝ}
  {τ β : ℝ} {x : Ω → Star d}

private theorem scaled_rateAvg {n d : ℕ} (f : Fin n → ℝ) :
    (d:ℝ)*rateAvg f = Vacancy.mass d f := by
  unfold rateAvg Vacancy.mass
  ring

omit [IsProbabilityMeasure ν] in
private theorem row_limit (h : Approx G p τ (ν.map x)) (hx : Measurable x)
    (f : Row → ℝ) (hf : Continuous f) :
    Tendsto (fun k => rateAvg (f ∘ graphRow (G k) τ (p k))) atTop
      (𝓝 (∫ ω, f (treeRow τ (x ω)) ∂ν)) := by
  have h₀ := h f hf
  rw [integral_map (f:=fun y => f (treeRow τ y)) hx.aemeasurable
    (hf.measurable.comp (treeRow_measurable τ)).aestronglyMeasurable] at h₀
  exact h₀

private def highSet {n : ℕ} (p : Fin n → ℝ) (τ : ℝ) : Finset (Fin n) :=
  univ.filter fun i => τ < p i

private theorem highSet_rate {n : ℕ → ℕ} {k : ℕ} (p : Fin (n k) → ℝ) (hτ : 0 < τ) :
    rateAvg (fun i => min 1 (upper τ (p i)/τ)) = ((highSet p τ).card:ℝ)/n k := by
  unfold rateAvg highSet
  congr 1
  rw [← sum_boole]
  apply sum_congr rfl
  intro i hi
  by_cases h : τ < p i
  · have h₁ : 1 ≤ p i/τ := (le_div_iff₀ hτ).mpr (by simpa using h.le)
    simp [upper,h,min_eq_left h₁]
  · simp [upper,h]

private theorem ramp_le_indicator {a : ℝ} (ha : 0 < a) (r : ℕ) (z : ℝ) :
    Field.Fine.ramp a 0 r z ≤ (if a < z then 1 else 0) := by
  by_cases hz : a < z
  · simpa [hz] using (Field.Fine.ramp_unit a 0 r z).2
  · have h : (r:ℝ)/a*(z-a) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity)
      (sub_nonpos.mpr (le_of_not_gt hz))
    simp [Field.Fine.ramp,hz,max_eq_right h]

/-- The open vacancy-cap event passes from the finite graph count without
requiring that the cap itself be a nonatom. -/
theorem tail_clipping_of_approx (h : Approx G p τ (ν.map x)) (hx : Measurable x)
    {cap C : ℝ} (hcap : 0 < cap)
    (hfinite : ∀ᶠ k in atTop,
      (d:ℝ)*rateAvg (fun i => if cap < (graphRow (G k) τ (p k) i).2.2.2.2
        then 1 else 0) ≤ C) :
    (d:ℝ)*(∫ ω, if cap < (treeRow τ (x ω)).2.2.2.2 then 1 else 0 ∂ν) ≤ C := by
  let z : Ω → ℝ := fun ω => (treeRow τ (x ω)).2.2.2.2
  have hz : Measurable z := ((treeRow_measurable τ).comp hx).snd.snd.snd.snd
  have hc (r : ℕ) : Continuous (fun z : ℝ => Field.Fine.ramp cap 0 r z) := by
    unfold Field.Fine.ramp
    fun_prop
  have hr (r : ℕ) : (d:ℝ)*(∫ ω, Field.Fine.ramp cap 0 r (z ω) ∂ν) ≤ C := by
    apply le_of_tendsto ((row_limit h hx (fun y => Field.Fine.ramp cap 0 r y.2.2.2.2)
      ((hc r).comp continuous_snd.snd.snd.snd)).const_mul (d:ℝ))
    filter_upwards [hfinite] with k hk
    apply le_trans _ hk
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg d)
    unfold rateAvg
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg (n k))
    exact sum_le_sum fun i _ => ramp_le_indicator hcap r _
  have hd : Tendsto (fun r => ∫ ω, Field.Fine.ramp cap 0 r (z ω) ∂ν) atTop
      (𝓝 (∫ ω, if cap < z ω then 1 else 0 ∂ν)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => 1)
      (fun r => ((hc r).measurable.comp hz).aestronglyMeasurable) (integrable_const _) ?_ ?_
    · intro r
      exact Eventually.of_forall fun ω => by
        rw [Real.norm_eq_abs,abs_of_nonneg (Field.Fine.ramp_unit cap 0 r (z ω)).1]
        exact (Field.Fine.ramp_unit cap 0 r (z ω)).2
    · exact Eventually.of_forall fun ω => Field.Fine.ramp_limit hcap le_rfl (z ω)
  exact le_of_tendsto (hd.const_mul _) (Eventually.of_forall hr)

private theorem count_le_norm {n d : ℕ} {z K : ℝ} (hn : 0 < n) (hd : 0 < d) :
    (d:ℝ)*(z/n) ≤ K ↔ z ≤ K*N n d := by
  have hd' : (0:ℝ) < d := Nat.cast_pos.mpr hd
  have hn' : (0:ℝ) < n := Nat.cast_pos.mpr hn
  rw [← mul_div_assoc,div_le_iff₀ hn',mul_comm (d:ℝ) z,← le_div_iff₀ hd',N,mul_div_assoc]

private theorem cut_rate_eq {n : ℕ} (G : Graph n) (p : Fin n → ℝ) {cap : ℝ} (hcap : 0 ≤ cap) :
    rateAvg (fun i => if cap < (graphRow G τ p i).2.2.2.2 then 1 else 0) =
      (Vacancy.graphExcess G (highSet p τ) (upper τ ∘ p) cap:ℝ)/n := by
  unfold rateAvg
  rw [← Vacancy.raw_excess G (highSet p τ) (upper τ ∘ p) hcap, ← sum_boole]
  rfl

private theorem trim_rate_eq {n : ℕ} (G : Graph n) (p : Fin n → ℝ) {cap : ℝ} (hcap : 0 ≤ cap) :
    rateAvg (fun i => min ((graphRow G τ p i).2.2.2.2) cap) =
      Vacancy.total G (highSet p τ) (upper τ ∘ p) cap/n := by
  unfold rateAvg
  rw [← Vacancy.raw_trimmed G (highSet p τ) (upper τ ∘ p) hcap]
  rfl

private theorem raw_rate_eq {n : ℕ} (G : Graph n) (p : Fin n → ℝ)
    (hp : ∀ i, 0 ≤ upper τ (p i) ∧ upper τ (p i) ≤ 0.514) :
    rateAvg (fun i => (graphRow G τ p i).2.2.2.2) =
      Vacancy.total G (highSet p τ) (upper τ ∘ p) 1/n := by
  unfold rateAvg
  rw [← Vacancy.raw_total G (highSet p τ) (upper τ ∘ p) hp]
  rfl

/-- Finite product estimates on the common diagonal give the exterior mass
and the exceptional count for the same limiting field. -/
theorem tail_vacancy_of_approx (h : Approx G p τ (ν.map x)) (hx : Measurable x)
    (r : Ready d β) (hτ : 0 < τ) (hp : ∀ k i, 0 ≤ p k i ∧ p k i ≤ 0.514)
    (hpos : ∀ᶠ k in atTop, 0 < n k) (hclaim : ∀ᶠ k in atTop, Vacancy.Claim d β (n k) (G k)) :
    let S := (d:ℝ)*(∫ ω, if τ < (x ω).1 then 1 else 0 ∂ν)
    let B := (d:ℝ)*(∫ ω, upper τ (x ω).1 ∂ν)
    let R₁ := (d:ℝ)*(∫ ω, (treeRow τ (x ω)).2.2.2.2 ∂ν)
    let Rt := (d:ℝ)*(∫ ω, min ((treeRow τ (x ω)).2.2.2.2) (trunc d β) ∂ν)
    let E := (d:ℝ)*(∫ ω, if trunc d β < (treeRow τ (x ω)).2.2.2.2 then 1 else 0 ∂ν)
    (S < 5*L d*power d β → B < 0.985*L d → power d 0.01 ≤ R₁) ∧
    (S < 10*L d → 0.985*L d ≤ B → B ≤ (1+β/5)*L d →
      |Rt/((d:ℝ)*exp (-B))-1| ≤ 7*power d (-β/3) ∧ E ≤ L d^2) ∧
    (S < 10*L d → (1+β/5)*L d < B →
      Rt ≤ 2*power d (-β/6) ∧ E ≤ L d^2) := by
  intro S B R₁ Rt E
  let H := fun k => highSet (p k) τ
  let w := fun k => upper τ ∘ p k
  let b := fun k => Vacancy.mass d (w k)
  have hweight (k i : _) : 0 ≤ w k i ∧ w k i ≤ 0.514 := by
    change 0 ≤ upper τ (p k i) ∧ upper τ (p k i) ≤ 0.514
    unfold upper
    split
    · exact hp k i
    · norm_num
  have hsupport (k i : _) (hi : i ∉ H k) : w k i = 0 := by
    have hi' : ¬ τ < p k i := by simpa [H,highSet] using hi
    simp [w,upper,hi']
  have hc : ∀ᶠ k in atTop, _ := hclaim.mono fun k hk =>
    hk (H k) (w k) (hweight k) (hsupport k)
  have hb : Tendsto b atTop (𝓝 B) :=
    ((row_limit h hx Prod.fst continuous_fst).const_mul (d:ℝ)).congr
      (fun k => scaled_rateAvg (w k))
  have hs : Tendsto (fun k => (d:ℝ)*(((H k).card:ℝ)/n k)) atTop (𝓝 S) := by
    have hh := (row_limit h hx (fun z => min 1 (z.1/τ))
      (continuous_const.min (continuous_fst.div_const τ))).const_mul (d:ℝ)
    have he (ω : Ω) : min 1 ((treeRow τ (x ω)).1/τ) =
        (if τ < (x ω).1 then 1 else 0) := by
      by_cases h0 : τ < (x ω).1
      · have h₁ : 1 ≤ (x ω).1/τ := (le_div_iff₀ hτ).mpr (by simpa using h0.le)
        simp [treeRow,upper,h0,min_eq_left h₁]
      · simp [treeRow,upper,h0]
    have hEq : (∫ ω, min 1 ((treeRow τ (x ω)).1/τ) ∂ν) =
        ∫ ω, if τ < (x ω).1 then (1:ℝ) else 0 ∂ν :=
      integral_congr_ae (Eventually.of_forall he)
    rw [hEq] at hh
    exact hh.congr fun k => congrArg ((d:ℝ)*·) (highSet_rate (p k) hτ)
  have ht : 0 < trunc d β := rpow_pos_of_pos r.hp _
  have hr₁ : Tendsto (fun k => (d:ℝ)*(Vacancy.total (G k) (H k) (w k) 1/n k))
      atTop (𝓝 R₁) :=
    ((row_limit h hx (fun y => y.2.2.2.2) continuous_snd.snd.snd.snd).const_mul (d:ℝ)).congr
      (fun k => congrArg ((d:ℝ)*·) (raw_rate_eq (G k) (p k) (hweight k)))
  have hrt : Tendsto (fun k => (d:ℝ)/n k*Vacancy.total (G k) (H k) (w k) (trunc d β))
      atTop (𝓝 Rt) := by
    apply ((row_limit h hx (fun y => min (y.2.2.2.2) (trunc d β))
      (continuous_snd.snd.snd.snd.min continuous_const)).const_mul (d:ℝ)).congr
    intro k
    change (d:ℝ)*rateAvg (fun i => min ((graphRow (G k) τ (p k) i).2.2.2.2) _) = _
    rw [trim_rate_eq (G k) (p k) ht.le]
    ring
  have he (hE : ∀ᶠ k in atTop, (Vacancy.graphExcess (G k) (H k) (w k) (trunc d β):ℝ)
      ≤ L d^2*N (n k) d) : E ≤ L d^2 := by
    apply tail_clipping_of_approx h hx ht
    filter_upwards [hE,hpos] with k hk hnk
    rw [cut_rate_eq (G k) (p k) ht.le]
    exact (count_le_norm hnk r.hd).mpr hk
  have hc₀ (K : ℝ) (hK : S < K) :
      ∀ᶠ k in atTop, ((H k).card:ℝ) ≤ K*N (n k) d := by
    filter_upwards [hs.eventually (gt_mem_nhds hK),hpos] with k hk hnk
    exact (count_le_norm hnk r.hd).mp hk.le
  refine ⟨?_,?_,?_⟩
  · intro hS hB
    have hl : B < 0.986*L d := by linarith [r.hL]
    apply ge_of_tendsto hr₁
    filter_upwards [hc,hc₀ _ hS,hb.eventually (gt_mem_nhds hl)] with k hk hcard hkB
    have hh := (hk.1 (by convert hcard using 1 <;> ring) hkB.le).1
    have hpow : (d:ℝ)*power d (-0.99) = power d 0.01 := by
      unfold power
      calc
        _ = (d:ℝ)^((1:ℝ)+(-0.99)) := by rw [rpow_add r.hp,rpow_one]
        _ = _ := by norm_num
    rw [← hpow]
    exact mul_le_mul_of_nonneg_left hh r.hp.le
  · intro hS hB hB'
    have hl : 0.984*L d < B := by linarith [r.hL]
    have hu : B < (1+β/4)*L d := hB'.trans_lt
      (mul_lt_mul_of_pos_right (by linarith [r.pos]) (by linarith [r.hL]))
    have hm : ∀ᶠ k in atTop,
        |((d:ℝ)/n k*Vacancy.total (G k) (H k) (w k) (trunc d β))/((d:ℝ)*exp (-b k))-1| ≤
          7*power d (-β/3) ∧
        (Vacancy.graphExcess (G k) (H k) (w k) (trunc d β):ℝ) ≤ L d^2*N (n k) d := by
      filter_upwards [hc,hc₀ _ hS,hb.eventually (lt_mem_nhds hl),
        hb.eventually (gt_mem_nhds hu)] with k hk hcard hlo hup
      obtain ⟨h₁,_,h₂,_⟩ := hk.2.1 (by convert hcard using 1 <;> ring) hlo.le hup.le
      exact ⟨h₁,h₂⟩
    refine ⟨?_,he (hm.mono fun _ hk => hk.2)⟩
    have hne : (d:ℝ)*exp (-B) ≠ 0 := (mul_pos r.hp (exp_pos _)).ne'
    have htend := ((hrt.div (((continuous_exp.tendsto _).comp hb.neg).const_mul (d:ℝ))
      hne).sub_const 1).abs
    exact le_of_tendsto htend (hm.mono fun _ hk => hk.1)
  · intro hS hB
    have hl : (1+β/6)*L d < B := lt_trans
      (mul_lt_mul_of_pos_right (by linarith [r.pos]) (by linarith [r.hL])) hB
    have hm : ∀ᶠ k in atTop,
        (d:ℝ)/n k*Vacancy.total (G k) (H k) (w k) (trunc d β) ≤ 2*power d (-β/6) ∧
        (Vacancy.graphExcess (G k) (H k) (w k) (trunc d β):ℝ) ≤ L d^2*N (n k) d := by
      filter_upwards [hc,hc₀ _ hS,hb.eventually (lt_mem_nhds hl)] with k hk hcard hlo
      exact hk.2.2 (by convert hcard using 1 <;> ring) hlo.le
    exact ⟨le_of_tendsto hrt (hm.mono fun _ hk => hk.1),he (hm.mono fun _ hk => hk.2)⟩

variable {V : Type} {N : V → Fin d → V} {v : V}
  {σ : ∀ k, Fin (n k) → Bool} {c : ∀ k, RandomCover N v (G k) (σ k)}
  {μ : Measure (V → Bool)} [IsProbabilityMeasure μ]

/-- The paper's two exterior-test normalizations and its large-B vacancy
bound, all expressed using the designated Gibbs tail occupancies. -/
theorem CoverLimit.tail_vacancy_regimes (h : CoverLimit N v c μ id)
    (rev : ∀ w j, ∃ k, N (N w j) k = w)
    {l : ℝ} (wide : Field.Wide d β) (hl : 0 < l) (hl' : l ≤ 1.05) (hτ : 0 < τ)
    (u : V → (V → Bool) → ℝ) (R : ℕ → ℕ)
    (hp : ∀ w, TailPosterior N μ w (u w))
    (ha : ∀ᵐ ω ∂μ, Aligned l (u v ω, fun j => u (N v j) ω))
    (hlim : ∀ᵐ ω ∂μ, Tendsto (fun k => msgStar N v ω l (R k)) atTop
      (𝓝 (u v ω, fun j => u (N v j) ω)))
    (hno : ∀ᵐ ω ∂μ, Nonatom τ (u v ω, fun j => u (N v j) ω))
    (hpos : ∀ᶠ k in atTop, 0 < n k)
    (hclaim : ∀ᶠ k in atTop, Vacancy.Claim d β (n k) (G k)) :
    let S := (d:ℝ)*(∫ ω, if τ < u v ω then 1 else 0 ∂μ)
    let B := (d:ℝ)*(∫ ω, upper τ (u v ω) ∂μ)
    let R₁ := (d:ℝ)*(∫ ω, lowExteriorWeight N v u τ 1 ω ∂μ)
    let Rt := (d:ℝ)*(∫ ω, lowExteriorWeight N v u τ (trunc d β) ω ∂μ)
    let E := (d:ℝ)*(∫ ω, tailClippingIndicator N v u τ (trunc d β) ω ∂μ)
    (S < 5*L d*power d β → B < 0.985*L d →
      power d 0.01 ≤ R₁ ∧ 0 < R₁ ∧ 2*L d*1 ≤ power d (-β)*R₁ ∧
      (d:ℝ)*(∫ ω, tailClippingIndicator N v u τ 1 ω ∂μ) = 0) ∧
    (S < 10*L d → 0.985*L d ≤ B → B ≤ (1+β/5)*L d →
      |Rt/((d:ℝ)*exp (-B))-1| ≤ 7*power d (-β/3) ∧ E ≤ L d^2 ∧
      power d (-β/5)/2 ≤ Rt ∧ 0 < Rt ∧ 2*L d*trunc d β ≤ power d (-β)*Rt) ∧
    (S < 10*L d → (1+β/5)*L d < B →
      Rt ≤ 2*power d (-β/6) ∧ E ≤ L d^2) := by
  intro S B R₁ Rt E
  let x : (V → Bool) → Star d := fun ω => (u v ω, fun j => u (N v j) ω)
  have hu (w : V) : Measurable (u w) := ((hp w).1 0).mono (outside_sub _) le_rfl
  have hx : Measurable x := (hu v).prodMk (measurable_pi_lambda _ fun j => hu (N v j))
  have hmap : ∀ᵐ y ∂μ.map x, Nonatom τ y := by
    apply (ae_map_iff hx.aemeasurable ?_).mpr hno
    have he : {y : Star d | Nonatom τ y} =
        {y : Star d | y.1 ≠ τ} ∩ ⋂ j, {y : Star d | y.2 j ≠ τ} := by
      ext y
      simp [Nonatom]
    rw [he]
    refine (measurableSet_eq_fun measurable_fst measurable_const).compl.inter
      (MeasurableSet.iInter fun j => ?_)
    exact (measurableSet_eq_fun ((measurable_pi_apply j).comp measurable_snd) measurable_const).compl
  obtain ⟨φ,hφ,happ⟩ := h.approx rev hl.le R x hx hlim hmap
  have hr := wide.toReady
  have hθ : l/(1+l) ≤ 0.514 := (div_le_iff₀ (by positivity)).mpr (by linarith)
  have hpr (k : ℕ) (i : Fin (n (φ k))) :
      0 ≤ fieldMsg (G (φ k)) (σ (φ k)) l (R k) i ∧
      fieldMsg (G (φ k)) (σ (φ k)) l (R k) i ≤ 0.514 := by
    obtain ⟨h₀,h₁⟩ := Field.msg_theta (G (φ k)) hl.le (σ (φ k)) (R k) i
    exact ⟨h₀,h₁.trans hθ⟩
  have hv := tail_vacancy_of_approx happ hx hr hτ hpr (hφ.eventually hpos) (hφ.eventually hclaim)
  have hcap : 0 < trunc d β := rpow_pos_of_pos hr.hp _
  have hvac {t : ℝ} (ht : 0 ≤ t) (ω : V → Bool) :
      min ((treeRow τ (x ω)).2.2.2.2) t = lowExteriorWeight N v u τ t ω := by
    by_cases hh : τ < u v ω
    · simp [treeRow,x,lowExteriorWeight,hh,min_eq_left ht]
    · simp [treeRow,x,lowExteriorWeight,hh,min_comm]
  have hclip {t : ℝ} (ht : 0 ≤ t) (ω : V → Bool) :
      (if t < (treeRow τ (x ω)).2.2.2.2 then (1:ℝ) else 0) = tailClippingIndicator N v u τ t ω := by
    by_cases hh : τ < u v ω
    · simp [tailClippingIndicator,treeRow,x,hh,not_le.mpr hh,not_lt.mpr ht]
    · simp [tailClippingIndicator,treeRow,x,hh,le_of_not_gt hh]
  have hprod : ∀ᵐ ω ∂μ, (∏ j, (1 - upper τ (u (N v j) ω))) ≤ 1 := by
    filter_upwards [ha] with ω hw
    have huj (j : Fin d) : 0 ≤ upper τ (u (N v j) ω) ∧ upper τ (u (N v j) ω) ≤ 1 := by
      have hh := (hw.equation hl).2.2.1 j
      unfold upper
      split
      · exact ⟨hh.1.le,hh.2.1.trans (hθ.trans (by norm_num))⟩
      · norm_num
    exact prod_le_one (fun j _ => sub_nonneg.mpr (huj j).2)
      (fun j _ => sub_le_self _ (huj j).1)
  have hraw : (∫ ω, (treeRow τ (x ω)).2.2.2.2 ∂μ) =
      ∫ ω, lowExteriorWeight N v u τ 1 ω ∂μ := by
    apply integral_congr_ae
    filter_upwards [hprod] with ω hw
    by_cases hh : τ < u v ω
    · simp [treeRow,x,lowExteriorWeight,hh]
    · simp [treeRow,x,lowExteriorWeight,hh,min_eq_right hw]
  have hearly : (d:ℝ)*(∫ ω, tailClippingIndicator N v u τ 1 ω ∂μ) = 0 := by
    have he : tailClippingIndicator N v u τ 1 =ᵐ[μ] fun _ => (0:ℝ) := by
      filter_upwards [hprod] with ω hw
      simp [tailClippingIndicator,not_lt.mpr hw]
    rw [integral_congr_ae he,integral_zero,mul_zero]
  dsimp only at hv
  simp_rw [hraw,hvac hcap.le,hclip hcap.le] at hv
  refine ⟨?_,?_,hv.2.2⟩
  · intro hS hB
    have h₁ := hv.1 hS hB
    exact ⟨h₁,(rpow_pos_of_pos hr.hp _).trans_le h₁,
      wide.early_test.trans (mul_le_mul_of_nonneg_left h₁ (rpow_nonneg hr.hp.le _)),hearly⟩
  · intro hS hB hB'
    obtain ⟨he,hE⟩ := hv.2.1 hS hB hB'
    have h₁ := Field.r0_lower wide hB' he
    exact ⟨he,hE,h₁,(half_pos (rpow_pos_of_pos hr.hp _)).trans_le h₁,
      wide.middle_test.trans (mul_le_mul_of_nonneg_left h₁ (rpow_nonneg hr.hp.le _))⟩

end
end Transition.Band

#print axioms Transition.Band.tail_clipping_of_approx
#print axioms Transition.Band.tail_vacancy_of_approx
#print axioms Transition.Band.CoverLimit.tail_vacancy_regimes
