import Transition.GeometryVacancyFieldTailGood
import Transition.GeometryVacancyFieldTailSizeWhp
import Transition.GeometryVacancyFieldTailSupport
import Transition.GeometryVacancyFieldTailOccupancy
import Transition.GeometryVacancyFieldTailLargeMass
import Transition.GeometryVacancyFieldTailEarly
import Transition.GeometryCritical

namespace Transition.Band
noncomputable section
open Classical Filter Finset MeasureTheory P8Hardcore Real Vacancy
open scoped Topology

/-- The exterior tests and the middle-regime violation estimate on
one tail posterior field of an empirical Gibbs limit. -/
def TailPosteriorExterior : Prop :=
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
      B+M ≤ 2*L d ∧ 0 < M ∧
      (B < 0.985*L d → TailExteriorTests N v ν p β l τ 1 ∧
        (d:ℝ)*∫ ω, (if τ < p v ω then (1:ℝ) else 0) ∂ν ≤ 2*y d β) ∧
      (0.985*L d ≤ B → B ≤ (1+β/5)*L d →
        TailExteriorTests N v ν p β l τ (trunc d β) ∧
        (∀ x, Field.exterior d (log l) B x → |M-x| ≤ power d (-β/5)) ∧
        (d:ℝ)*∫ ω, (if τ < p v ω ∧ tailLowRow N v p τ ω <
            (1-p v ω)*(M-√(y d β)) then (1:ℝ) else 0) ∂ν ≤ 2*y d β) ∧
      ((1+β/5)*L d < B → M ≤ 2.1*power d (-β/6)+power d (-β)*L d^2)

theorem tail_posterior_exterior_proved : TailPosteriorExterior := by
  intro V d N v a ν hν n F σ c C l s α τ hl₀ β h hc wide hC hL hl hl' hs
    hα hα' hτ₀ hτ hpos hreg hjoint hcut hhalf hclaim X hX hcard p hp ha hnon B M
  have hv : v ∈ radius N 2 v := by simp [radius]
  have hn (j : Fin d) : N v j ∈ radius N 2 v :=
    in_radius N 1 v j (by simp [radius])
  have hb (w : V) : ∀ᵐ ω ∂ν, 0 ≤ p w ω ∧ p w ω ≤ 1 := by
    have hθ : l/(1+l) ≤ 1 := (div_le_iff₀ (by positivity)).mpr (by linarith)
    filter_upwards [ha w] with ω hw
    exact ⟨(hw.equation hl).1.le, (hw.equation hl).2.1.trans hθ⟩
  obtain ⟨φ, _, hφ⟩ := h.tail_common_sites (radius N 2 v) p hp hb
  let R : ℕ → ℕ := fun k => 2*φ k+2
  let x : (V → Bool) → Star d := fun ω => (p v ω, fun j => p (N v j) ω)
  have hx : Measurable x :=
    (((hp v).1 0).mono (outside_sub _) le_rfl).prodMk
      (measurable_pi_lambda _ fun j => (((hp (N v j)).1 0).mono (outside_sub _) le_rfl))
  have hlim : ∀ᵐ ω ∂ν, Tendsto (fun k => msgStar N v ω l (R k)) atTop (𝓝 (x ω)) := by
    filter_upwards [hφ] with ω hw
    exact (hw v hv).prodMk_nhds (tendsto_pi_nhds.mpr fun j => hw (N v j) (hn j))
  have hno : ∀ᵐ ω ∂ν, ∀ i : Option (Fin d), coord (x ω) i ≠ α ∧ coord (x ω) i ≠ τ := by
    filter_upwards [hnon v hv, ae_all_iff.mpr fun j => hnon (N v j) (hn j)] with ω hω hj
    intro i
    cases i with
    | none => exact hω
    | some j => exact hj j
  have hnoτ : ∀ᵐ ω ∂ν, Nonatom τ (x ω) :=
    hno.mono fun _ hw => ⟨(hw none).2,fun j => (hw (some j)).2⟩
  have hτpos : 0 < τ := (half_pos (rpow_pos_of_pos wide.toReady.hp _)).trans_le hτ₀
  obtain ⟨hm,hM,hMmax,hS⟩ :=
    hc.tail_occupancy_split wide.toReady hl hτ₀ p (hp v) (ha v) hpos X hX hcard
  have hS₀ : (d:ℝ)*(∫ ω, if τ < p v ω then 1 else 0 ∂ν) < 5*L d*power d β :=
    hS.trans_lt (mul_lt_mul_of_pos_right (by linarith [wide.toReady.hL])
      (rpow_pos_of_pos wide.toReady.hp _))
  have hS₁ := hc.tail_high_support a.rev hpos (by linarith : 1 ≤ C)
    wide.toReady hL hl hl' hs hα hα' hτ₀ hτ
    (hjoint.mono fun _ hk => hk.1) (hjoint.mono fun _ hk => hk.2.1)
    (hjoint.mono fun _ hk => hk.2.2) hx hlim (ha v) hno
  have het := tail_exterior_regimes_proved h hc wide hl hl' hτpos hτ hpos hreg hcut hclaim
    p hp ha (fun w hw => (hnon w hw).mono fun _ hj => hj.2) hM hMmax
  have hvac := hc.tail_vacancy_regimes a.rev wide hl hl' hτpos p R hp (ha v) hlim hnoτ hpos hclaim
  refine ⟨hm,hM,?_,?_,?_⟩
  · intro hB
    have ht := het.1 hS₀ hB
    refine ⟨ht,?_⟩
    have hmap : ∀ᵐ z ∂ν.map x, Nonatom τ z := by
      apply (ae_map_iff hx.aemeasurable ?_).mpr hnoτ
      have he : {z : Star d | Nonatom τ z} =
          {z : Star d | z.1 ≠ τ} ∩ ⋂ j, {z : Star d | z.2 j ≠ τ} := by
        ext z
        simp [Nonatom]
      rw [he]
      exact (measurableSet_eq_fun measurable_fst measurable_const).compl.inter
        (MeasurableSet.iInter fun j =>
          (measurableSet_eq_fun ((measurable_pi_apply j).comp measurable_snd) measurable_const).compl)
    obtain ⟨ψ,hψ,happ⟩ := hc.approx a.rev hl.le R x hx hlim hmap
    have hθ : l/(1+l) ≤ 0.514 := (div_le_iff₀ (by positivity)).mpr (by linarith)
    have hweights k i := (Field.msg_theta (F (ψ k)) hl.le (σ (ψ k)) (R k) i)
    exact tail_early_count p wide hl hl' hτ₀ hp (ha v) happ
      (hψ.eventually hpos) (fun k i => ⟨(hweights k i).1,(hweights k i).2.trans hθ⟩)
      (hψ.eventually hhalf) (hψ.eventually hclaim) hS₀ hB hM hMmax
      (hvac.1 hS₀ hB).1 (ht.1.1.trans ht.1.2) ht.2.2
  · intro hB hB'
    obtain ⟨hS',_,_⟩ := hS₁ hB
    obtain ⟨ht,hdist⟩ := het.2 hS' hB hB'
    have hR := (hvac.2.1 hS' hB hB').2.2.2.1
    refine ⟨ht,hdist,?_⟩
    exact hc.tail_middle_good a.rev wide hl hl' hτpos p R (by intro k; unfold R; omega)
      hp hlim hnoτ hpos hhalf hclaim hS' hB hB' hMmax hR ht
  · intro hB
    have hB₀ : 0.985*L d ≤ B := by
      linarith only [hB,mul_nonneg (show 0 ≤ β/5 by linarith [wide.toReady.pos])
        (show 0 ≤ L d by linarith [wide.toReady.hL]),wide.toReady.hL]
    obtain ⟨hS',_,_⟩ := hS₁ hB₀
    obtain ⟨hRt,hE⟩ := hvac.2.2 hS' hB
    have hle := (tail_low_mass_of_vacancy (v:=v) wide.toReady hl hl' hτ p hp (ha v)).2
    refine hle.trans ((add_le_add (mul_le_mul_of_nonneg_left hRt (by norm_num : 0 ≤ (1.05:ℝ)))
      (mul_le_mul_of_nonneg_left hE (rpow_nonneg wide.toReady.hp.le _))).trans_eq ?_)
    unfold power
    ring

/-- A common high-probability graph event for the exterior estimates,
including the first-moment bound on every independent configuration. -/
def TailExteriorGraphEvent (C : ℝ) (d n : ℕ) (G : Graph n) : Prop :=
  let β := jointSmall C/10000
  TailSizeGraphEvent C d n G ∧ CriticalCut 1000 (tiny d β) d G ∧
  CriticalCut 1000 (1/2) d G ∧ Vacancy.Claim d β n G ∧
  ∀ X : State G, ((X.val.card:ℝ)) ≤ 2*L d*Transition.N n d

def TailExteriorWhp : Prop :=
  TailPosteriorExterior ∧ ∀ C : ℝ, 1000 ≤ C → ∀ᶠ d in atTop,
    Field.Wide d (jointSmall C/10000) ∧ 2000/jointSmall C ≤ L d ∧
      WithHighProbabilityDegree d (TailExteriorGraphEvent C d)

theorem tail_exterior_whp_proved : TailExteriorWhp := by
  refine ⟨tail_posterior_exterior_proved,?_⟩
  intro C hC
  obtain ⟨hβ,hβ',_⟩ := Field.exponents (by linarith : 1 ≤ C)
  have hL : Tendsto L atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [Field.wide_eventually hβ hβ',tail_size_events_whp C hC,
    Vacancy.claim_whp hβ hβ',independence_two_log_whp,
    hL.eventually (eventually_ge_atTop (2000/jointSmall C))]
    with d w hsize hclaim hind hlarge
  have r := w.toReady
  have ht := critical_cut_whp r.hL r.hd r.ht (by linarith [r.negligible])
  have hh := critical_cut_whp r.hL r.hd (by norm_num : (0:ℝ) < 1/2)
    (by norm_num : (1:ℝ)/2 ≤ 1)
  exact ⟨w,hlarge,Vacancy.joint_event hsize
    (Vacancy.joint_event ht (Vacancy.joint_event hh (Vacancy.joint_event hclaim hind)))⟩

end
end Transition.Band

#print axioms Transition.Band.tail_posterior_exterior_proved
#print axioms Transition.Band.tail_exterior_whp_proved
