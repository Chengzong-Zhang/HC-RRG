import Transition.GeometryVacancyFieldTailExterior
import Transition.GeometryVacancyFieldSlack

namespace Transition.Band
noncomputable section
open Classical Filter Finset MeasureTheory P8Hardcore Real Vacancy
open scoped Topology

/-- The actual large-B profile from the joint count and the exterior mass,
with the same cutoff and the same Gibbs posterior in both estimates. -/
def TailPosteriorLargeProfile : Prop :=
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
      let κ := jointKappa C
      (1+β/5)*L d < B →
      1.05*power d (-β/5) ≤ 0.01 →
      power d (-κ/3)+3*L d*power d (-β/5) ≤ power d (-2*(κ/10)) →
      2.1*power d (-β/6)+power d (-β)*L d^2+1.05*power d (-β/5) ≤
        power d (-2*(κ/10)) →
      ∃ x, Field.exterior d (log l) B x ∧ x ∈ Set.Ioc (0:ℝ) 0.15 ∧
        -0.1 ≤ log l-x ∧
        slope d s x (log l) ≤ power d (-2*(κ/10)) ∧
        |(B+M)-(L d+log l-log x)| ≤ power d (-2*(κ/10))

theorem tail_posterior_large_profile_proved : TailPosteriorLargeProfile := by
  intro V d N v a ν hν n F σ c C l s α τ hl₀ β h hc wide hC hL hl hl' hs
    hα hα' hτ₀ hτ hpos hreg hjoint hcut hhalf hclaim X hX hcard p hp ha hnon
    B M κ hB h₀ h₁ h₂
  let r := wide.toReady
  have hv : v ∈ radius N 1 v := by simp [radius]
  have hn (j : Fin d) : N v j ∈ radius N 1 v :=
    in_radius N 0 v j (by simp [radius])
  have hb (w : V) : ∀ᵐ ω ∂ν, 0 ≤ p w ω ∧ p w ω ≤ 1 := by
    have hθ : l/(1+l) ≤ 1 := (div_le_iff₀ (by positivity)).mpr (by linarith)
    filter_upwards [ha w] with ω hw
    exact ⟨(hw.equation hl).1.le,(hw.equation hl).2.1.trans hθ⟩
  obtain ⟨φ,_,hφ⟩ := h.tail_common_sites (radius N 1 v) p hp hb
  let x : (V → Bool) → Star d := fun ω => (p v ω,fun j => p (N v j) ω)
  have hx : Measurable x :=
    (((hp v).1 0).mono (outside_sub _) le_rfl).prodMk
      (measurable_pi_lambda _ fun j => (((hp (N v j)).1 0).mono (outside_sub _) le_rfl))
  have hlim : ∀ᵐ ω ∂ν, Tendsto (fun k => msgStar N v ω l (2*φ k+2)) atTop (𝓝 (x ω)) := by
    filter_upwards [hφ] with ω hw
    exact (hw v hv).prodMk_nhds (tendsto_pi_nhds.mpr fun j => hw (N v j) (hn j))
  have hv₂ : v ∈ radius N 2 v := by simp [radius]
  have hn₂ (j : Fin d) : N v j ∈ radius N 2 v :=
    in_radius N 1 v j (by simp [radius])
  have hno : ∀ᵐ ω ∂ν, ∀ i : Option (Fin d), coord (x ω) i ≠ α ∧ coord (x ω) i ≠ τ := by
    filter_upwards [hnon v hv₂,ae_all_iff.mpr fun j => hnon (N v j) (hn₂ j)] with ω hω hj
    intro i
    cases i with
    | none => exact hω
    | some j => exact hj j
  have hB₀ : 0.985*L d ≤ B := by
    linarith only [hB,mul_nonneg (show 0 ≤ β/5 by linarith [r.pos])
      (show 0 ≤ L d by linarith [r.hL]),r.hL]
  obtain ⟨_,hθ,hB'⟩ := hc.tail_high_support a.rev hpos (by linarith : 1 ≤ C)
    r hL hl hl' hs hα hα' hτ₀ hτ
    (hjoint.mono fun _ hk => hk.1) (hjoint.mono fun _ hk => hk.2.1)
    (hjoint.mono fun _ hk => hk.2.2) hx hlim (ha v) hno hB₀
  have he := tail_posterior_exterior_proved h hc wide hC hL hl hl' hs
    hα hα' hτ₀ hτ hpos hreg hjoint hcut hhalf hclaim X hX hcard p hp ha hnon
  have hlb : exp (log l) ≤ 1.05 := by rwa [exp_log hl]
  obtain ⟨z,hz,_⟩ := Field.exterior_exists r.hd (log l) B
  have hz' := Field.exterior_small r hz hlb hB.le
  have hM := he.2.1.le
  have hM' := he.2.2.2.2 hB
  change 0 ≤ M at hM
  change M ≤ 2.1*power d (-β/6)+power d (-β)*L d^2 at hM'
  obtain ⟨hg,htotal⟩ := Field.exterior_profile (M:=M) r.hd hz hs.1.le
    (by rw [mul_comm]; exact hB')
  have hbmin := Field.logistic_lower_activity hθ
  have hz₀ := hz'.trans h₀
  obtain ⟨_,hs',_⟩ := scale_sandwich r.hd r.logbig hs
  refine ⟨z,hz,⟨hz.1,by linarith only [hz₀]⟩,by linarith only [hbmin,hz₀],?_,?_⟩
  · have hpow : 0 ≤ power d (-β/5) := rpow_nonneg r.hp.le _
    have hL₀ : 0 ≤ L d := by linarith [r.hL]
    linarith only [hg,h₁,mul_le_mul_of_nonneg_left hz' hs.1.le,
      mul_le_mul_of_nonneg_right hs' hpow,mul_nonneg hL₀ hpow]
  · rw [abs_of_nonneg hM] at htotal
    linarith only [htotal,h₂,hM',hz']

def TailLargeProfileWhp : Prop :=
  TailPosteriorLargeProfile ∧ ∀ C : ℝ, 1000 ≤ C → ∀ᶠ d in atTop,
    let β := jointSmall C/10000
    let κ := jointKappa C
    Field.Wide d β ∧ 2000/jointSmall C ≤ L d ∧
    WithHighProbabilityDegree d (TailExteriorGraphEvent C d) ∧
    1.05*power d (-β/5) ≤ 0.01 ∧
    power d (-κ/3)+3*L d*power d (-β/5) ≤ power d (-2*(κ/10)) ∧
    2.1*power d (-β/6)+power d (-β)*L d^2+1.05*power d (-β/5) ≤ power d (-2*(κ/10))

theorem tail_large_profile_whp_proved : TailLargeProfileWhp := by
  refine ⟨tail_posterior_large_profile_proved,?_⟩
  intro C hC
  obtain ⟨_,_,hk,hk'⟩ := Field.exponents (by linarith : 1 ≤ C)
  filter_upwards [tail_exterior_whp_proved.2 C hC,Field.exterior_slack hk hk'] with d he hs
  exact ⟨he.1,he.2.1,he.2.2,hs⟩

end
end Transition.Band

#print axioms Transition.Band.tail_large_profile_whp_proved
