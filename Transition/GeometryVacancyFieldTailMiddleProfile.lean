import Transition.GeometryVacancyFieldTailExterior
import Transition.GeometryVacancyFieldTailShift

namespace Transition.Band
noncomputable section
open Classical Filter Finset MeasureTheory P8Hardcore Real Vacancy
open scoped Topology

/-- The middle profile on the actual posterior. The strict violation budget
and the exterior comparison are evaluated at the same low mass. -/
def TailPosteriorMiddleProfile : Prop :=
  ∀ {V : Type} {d : ℕ} {N : V → Fin d → V} {v : V} {a : Forward N}
    {ν : Measure (V → Bool)} [IsProbabilityMeasure ν]
    {n : ℕ → ℕ} {F : ∀ k, Graph (n k)} {σ : ∀ k, Fin (n k) → Bool}
    {c : ∀ k, RandomCover N v (F k) (σ k)}
    {C l s α τ : ℝ} {hl₀ : 0 ≤ l},
    let β := jointSmall C/10000
    GibbsBalls a ν l hl₀ → CoverLimit N v c ν id → Field.Wide d β →
    1000 ≤ C → 2000/jointSmall C ≤ L d →
    0 < l → l ≤ 1.05 → Scale d s →
    jointSmall C ≤ α → α ≤ 2*jointSmall C →
    power d (-β)/2 ≤ τ → τ ≤ power d (-β) →
    (∀ᶠ k in atTop, 0 < n k) →
    (∀ k i, ((F k).neighborSet i).ncard = d) →
    (∀ᶠ k in atTop, TailSizeGraphEvent C d (n k) (F k)) →
    (∀ᶠ k in atTop, CriticalCut 1000 (tiny d β) d (F k)) →
    (∀ᶠ k in atTop, CriticalCut 1000 (1/2) d (F k)) →
    (∀ᶠ k in atTop, Vacancy.Claim d β (n k) (F k)) →
    ∀ X : ∀ k, State (F k),
      (∀ k i, σ k i = true ↔ i ∈ (X k).val) →
      (∀ᶠ k in atTop, ((X k).val.card:ℝ) ≤ 2*L d*Transition.N (n k) d) →
    ∀ p : V → (V → Bool) → ℝ,
      (∀ w, TailPosterior N ν w (p w)) →
      (∀ w, ∀ᵐ ω ∂ν, Aligned l (p w ω, fun j => p (N w j) ω)) →
      (∀ w ∈ radius N 2 v, ∀ᵐ ω ∂ν, p w ω ≠ α ∧ p w ω ≠ τ) →
      let B := (d:ℝ) * ∫ ω, upper τ (p v ω) ∂ν
      let M := (d:ℝ) * ∫ ω, lower τ (p v ω) ∂ν
      let a₀ := jointSmall C
      let κ := jointKappa C
      let A := tailIndicator (fun z => α < z)
      let T := tailIndicator (fun z => τ < z ∧ z ≤ α)
      let r := (d:ℝ)*(∫ ω, A (p v ω) ∂ν)
      let u := (d:ℝ)*(∫ ω, T (p v ω) ∂ν)
      let t := (d:ℝ)*(∫ ω, A (p v ω)*(∑ j, A (p (N v j) ω)) ∂ν)/2
      let m := M-√(y d β)
      0.985*L d ≤ B → B ≤ (1+β/5)*L d →
      0.48 < h (log l-m) ∧
      B ≤ h (log l-m)*r-(2/3)*a₀^2*t+2*a₀*u+2*y d β ∧
      B ≤ s*h (log l-M)+power d (-κ/3)+2*y d β+3*L d*√(y d β) ∧
      (power d (-β/5)+√(y d β) ≤ 0.01 →
        power d (-κ/3)+2*y d β+3*L d*(power d (-β/5)+√(y d β)) ≤
          power d (-2*(κ/10)) →
        power d (-β/5) ≤ power d (-2*(κ/10)) →
        ∃ x, Field.exterior d (log l) B x ∧ x ∈ Set.Ioc (0:ℝ) 0.15 ∧
          -0.1 ≤ log l-x ∧ slope d s x (log l) ≤ power d (-2*(κ/10)) ∧
          |(B+M)-(L d+log l-log x)| ≤ power d (-2*(κ/10)))

theorem tail_posterior_middle_profile_proved : TailPosteriorMiddleProfile := by
  intro V d N v a ν hν n F σ c C l s α τ hl₀ β h hc wide hC hL hl hl' hs
    hα hα' hτ₀ hτ hpos hreg hjoint hcut hhalf hclaim X hX hcard p hp ha hnon
    B M a₀ κ A T r u t m hB hB'
  have hrdy := wide.toReady
  have hC₁ : 1 ≤ C := by linarith
  have hb (w : V) : ∀ᵐ ω ∂ν, 0 ≤ p w ω ∧ p w ω ≤ 1 := by
    have hθ : l/(1+l) ≤ 1 := (div_le_iff₀ (by positivity)).mpr (by linarith)
    filter_upwards [ha w] with ω hw
    exact ⟨(hw.equation hl).1.le,(hw.equation hl).2.1.trans hθ⟩
  have hv : v ∈ radius N 2 v := by simp [radius]
  have hn (j : Fin d) : N v j ∈ radius N 2 v :=
    in_radius N 1 v j (by simp [radius])
  obtain ⟨φ,_,hφ⟩ := h.tail_common_sites (radius N 2 v) p hp hb
  let z : (V → Bool) → Star d := fun ω => (p v ω,fun j => p (N v j) ω)
  have hz : Measurable z :=
    (((hp v).1 0).mono (outside_sub _) le_rfl).prodMk
      (measurable_pi_lambda _ fun j => (((hp (N v j)).1 0).mono (outside_sub _) le_rfl))
  have hlim : ∀ᵐ ω ∂ν, Tendsto (fun k => msgStar N v ω l (2*φ k+2)) atTop (𝓝 (z ω)) := by
    filter_upwards [hφ] with ω hw
    exact (hw v hv).prodMk_nhds (tendsto_pi_nhds.mpr fun j => hw (N v j) (hn j))
  have hno : ∀ᵐ ω ∂ν, ∀ i : Option (Fin d), coord (z ω) i ≠ α ∧ coord (z ω) i ≠ τ := by
    filter_upwards [hnon v hv,ae_all_iff.mpr fun j => hnon (N v j) (hn j)] with ω hω hj
    intro i
    cases i with
    | none => exact hω
    | some j => exact hj j
  have hj := hc.tail_joint_of_high_mass a.rev hpos hrdy.hd hC₁ hL hl hl' hα hα' hτ₀ hs
    (hjoint.mono fun _ hk => hk.1) (hjoint.mono fun _ hk => hk.2.1)
    (hjoint.mono fun _ hk => hk.2.2) hz hlim (ha v) hno hB
  have ha₀ : 0 < a₀ := by unfold a₀ jointSmall; positivity
  have hLa : 2000 ≤ L d*a₀ := (div_le_iff₀ ha₀).mp hL
  have hpβ : 0 < power d β := rpow_pos_of_pos hrdy.hp _
  have hLa' : L d ≤ power d β := by
    nlinarith only [hrdy.margin,hrdy.hL,sq_nonneg (L d-1)]
  have hτα : τ ≤ α := by
    refine hτ.trans (le_trans (?_ : power d (-β) ≤ a₀) hα)
    rw [power,rpow_neg hrdy.hp.le]
    change (power d β)⁻¹ ≤ a₀
    rw [inv_le_comm₀ hpβ ha₀]
    exact ((inv_le_iff_one_le_mul₀ ha₀).mpr (by linarith only [hLa])).trans hLa'
  have hext := tail_posterior_exterior_proved h hc wide hC hL hl hl' hs
    hα hα' hτ₀ hτ hpos hreg hjoint hcut hhalf hclaim X hX hcard p hp ha hnon
  obtain ⟨_,hX',hgood⟩ := hext.2.2.2.1 hB hB'
  obtain ⟨hθ,hmass,hθ',hclamp⟩ :=
    tail_shifted_mass hz (ha v) hC₁ hrdy hs hl hl' hα hα' hτα hj hB hgood
  change B ≤ Transition.h (log l-max 0 m)*s+power d (-κ/3)+2*y d β at hclamp
  refine ⟨hθ,hmass,?_,?_⟩
  · have he : log l-max 0 m-(log l-M) ≤ √(y d β) := by
      linarith only [le_max_right (0:ℝ) m,show m = M-√(y d β) from rfl]
    have hh := Field.logistic_shift (sqrt_nonneg (y d β)) he
    obtain ⟨_,hs',_⟩ := scale_sandwich hrdy.hd hrdy.logbig hs
    linarith only [hclamp,mul_le_mul_of_nonneg_right hh hs.1.le,
      mul_le_mul_of_nonneg_right hs' (sqrt_nonneg (y d β)),
      mul_nonneg (show 0 ≤ L d by linarith [hrdy.hL]) (sqrt_nonneg (y d β))]
  · intro h₀ h₁ h₂
    obtain ⟨x,hx,_⟩ := Field.exterior_exists hrdy.hd (log l) B
    have hlb : exp (log l) ≤ 1.05 := by rwa [exp_log hl]
    exact ⟨x,hx,Field.middle_exterior hrdy hs h₀ h₁ h₂ hlb hθ' hclamp hx (hX' x hx)⟩

/-- The middle-profile estimates and the analytic error budget hold on the
same high-probability graph event as the exterior tests. -/
def TailMiddleProfileWhp : Prop :=
  TailPosteriorMiddleProfile ∧ ∀ C : ℝ, 1000 ≤ C → ∀ᶠ d in atTop,
    let β := jointSmall C/10000
    let κ := jointKappa C
    Field.Wide d β ∧ 2000/jointSmall C ≤ L d ∧
    WithHighProbabilityDegree d (TailExteriorGraphEvent C d) ∧
    power d (-β/5)+√(y d β) ≤ 0.01 ∧
    power d (-κ/3)+2*y d β+3*L d*(power d (-β/5)+√(y d β)) ≤
      power d (-2*(κ/10)) ∧ power d (-β/5) ≤ power d (-2*(κ/10))

theorem tail_middle_profile_whp_proved : TailMiddleProfileWhp := by
  refine ⟨tail_posterior_middle_profile_proved,?_⟩
  intro C hC
  obtain ⟨_,_,hk,hk'⟩ := Field.exponents (by linarith : 1 ≤ C)
  filter_upwards [tail_exterior_whp_proved.2 C hC,Field.middle_slack hk hk'] with
    d he hs
  exact ⟨he.1,he.2.1,he.2.2,hs⟩

end
end Transition.Band

#print axioms Transition.Band.tail_posterior_middle_profile_proved
#print axioms Transition.Band.tail_middle_profile_whp_proved



