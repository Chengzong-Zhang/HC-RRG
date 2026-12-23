import Transition.GeometryVacancyFieldMarkovLimit
namespace Transition.Field
noncomputable section
open Real P8Hardcore Finset Classical Filter Vacancy
variable {C l β : ℝ} {n d : ℕ} {G : Graph n} {H : Finset (Fin n)} {p : Fin n → ℝ}

open Band MeasureTheory
open scoped Topology
variable {q : ℝ} {V : Type} {N : V → Fin d → V} {v : V}
variable {ν : Measure (V → Bool)} [IsProbabilityMeasure ν]
  {m : ℕ → ℕ} {F : ∀ k, Graph (m k)} {s : ∀ k, Fin (m k) → Bool}
  {c : ∀ k, RandomCover N v (F k) (s k)}
  {x : (V → Bool) → Star d} {R : ℕ → ℕ}
variable {w : V} {b : Forward N} {hl : 0 ≤ l} {φ : ℕ → ℕ}

theorem markov_test (h : GibbsBalls b ν l hl) (ht : TreeShape b)
    (ha : MarginalLimit b w hl ν q R) (hR : Tendsto R atTop atTop)
    (hq : q < 1) {i : Fin d} {S : Finset V} (hs : OtherSide b w i S)
    (f : (↑S → Bool) → ℝ) (hf : ∀ y, 0 ≤ f y ∧ f y ≤ 1) :
    (∫ ω, (spinBit (N w i) ω-transfer q*(1-spinBit w ω))*f (readSpin S ω) ∂ν) = 0 := by
  have hx (k) : ∃ g : BallState d (depthType d (R k)) → ℝ, OtherBranches i g ∧
      (∀ y, 0 ≤ g y ∧ g y ≤ 1) ∧
      (Seen b w i S (R k+2) → ∀ ω, g (b.obs w (R k) ω) = f (readSpin S ω)) := by
    by_cases hk : Seen b w i S (R k+2)
    · obtain ⟨g,hg,hg',hg''⟩ := hk.factor ht f hf
      exact ⟨g,hg,hg',fun _ => hg''⟩
    · exact ⟨fun _ => 0,fun _ _ _ _ => rfl,fun _ => ⟨le_rfl,zero_le_one⟩,
        fun hv => False.elim (hk hv)⟩
  choose g hg hg' hg'' using hx
  have h₁ := marginal_test h ha hq i g hg hg'
  have hz : Tendsto (fun _k : ℕ =>
      ∫ ω, (spinBit (N w i) ω-transfer q*(1-spinBit w ω))*f (readSpin S ω) ∂ν)
      atTop (𝓝 (∫ ω, (spinBit (N w i) ω-transfer q*(1-spinBit w ω))*f (readSpin S ω) ∂ν)) :=
    tendsto_const_nhds
  refine tendsto_nhds_unique hz (h₁.congr' ?_)
  filter_upwards [hR.eventually hs.seen] with k hk
  apply integral_congr_ae
  apply Eventually.of_forall
  intro ω
  change edgeTest q i (g k) (b.obs w (R k) ω) =
    (spinBit (N w i) ω-transfer q*(1-spinBit w ω))*f (readSpin S ω)
  rw [edgeTest,hg'' k hk ω]
  rfl

theorem markov_probability (h : GibbsBalls b ν l hl) (ht : TreeShape b)
    (ha : MarginalLimit b w hl ν q R) (hR : Tendsto R atTop atTop)
    (hq : q < 1) {i : Fin d} {S : Finset V} (hs : OtherSide b w i S) (y : ↑S → Bool) :
    (ν {ω | readSpin S ω = y ∧ ω (N w i) = true}).toReal =
      transfer q * (ν {ω | readSpin S ω = y ∧ ω w = false}).toReal := by
  let U := {ω | readSpin S ω = y ∧ ω (N w i) = true}
  let T := {ω | readSpin S ω = y ∧ ω w = false}
  have hm (z : V) (c : Bool) : MeasurableSet {ω : V → Bool | ω z = c} :=
    (show Measurable (fun ω : V → Bool => ω z) from measurable_pi_apply z) (measurableSet_singleton c)
  have hu : MeasurableSet U := (read_measurable S y).inter (hm _ _)
  have hv : MeasurableSet T := (read_measurable S y).inter (hm _ _)
  let f := fun a : ↑S → Bool => if a=y then (1:ℝ) else 0
  have hz := markov_test h ht ha hR hq hs f (fun a => by unfold f; split <;> norm_num)
  have he (ω) : (spinBit (N w i) ω-transfer q*(1-spinBit w ω))*f (readSpin S ω) =
      U.indicator (fun _ => (1:ℝ)) ω-T.indicator (fun _ => transfer q) ω := by
    by_cases hy : readSpin S ω = y
    · cases hc : ω (N w i) <;> cases hp : ω w <;>
        simp [f,U,T,Set.indicator,hy,spinBit,hc,hp]
    · simp [f,U,T,Set.indicator,hy]
  simp_rw [he] at hz
  rw [integral_sub ((integrable_const _).indicator hu) ((integrable_const _).indicator hv),
    integral_indicator hu,integral_indicator hv,setIntegral_const,setIntegral_const,
    smul_eq_mul,smul_eq_mul,mul_one,sub_eq_zero,mul_comm] at hz
  exact hz

end
end Transition.Field
#print axioms Transition.Field.markov_probability



