import Transition.SmallActivityBridgeEnvDomain
import Mathlib.MeasureTheory.Function.FactorsThrough
import Mathlib.Probability.Independence.Basic

namespace HC_RRG
open Classical Filter MeasureTheory ProbabilityTheory P8Hardcore Transition Transition.Band
open Transition.Table.Env Real
open scoped Topology ENNReal
noncomputable section
set_option maxHeartbeats 1000000

/-- Keeps the chosen sub-σ-field distinct from the ambient measurable-space instance. -/
structure EnvironmentSigma (Ω : Type) where
  space : MeasurableSpace Ω

/-- The ambient sample equipped only with its environment σ-field. -/
structure EnvironmentSample (Ω : Type) (_ : EnvironmentSigma Ω) where
  sample : Ω

instance environmentMeasurableSpace {Ω : Type} (Z : EnvironmentSigma Ω) :
    MeasurableSpace (EnvironmentSample Ω Z) := Z.space.comap EnvironmentSample.sample

def environmentRead {Ω : Type} (Z : EnvironmentSigma Ω) (x : Ω) : EnvironmentSample Ω Z := ⟨x⟩

private theorem environment_read_comap {Ω : Type} (Z : EnvironmentSigma Ω) :
    (inferInstance : MeasurableSpace (EnvironmentSample Ω Z)).comap (environmentRead Z) = Z.space := by
  change (Z.space.comap EnvironmentSample.sample).comap (environmentRead Z) = Z.space
  rw [MeasurableSpace.comap_comp]
  change Z.space.comap id = Z.space
  rw [MeasurableSpace.comap_id]

def jointRead {Ω S : Type} (Z : EnvironmentSigma Ω) (X : Ω → S) (x : Ω) :
    EnvironmentSample Ω Z × S := (environmentRead Z x,X x)

theorem joint_read_comap {Ω S : Type} [mS : MeasurableSpace S]
    (Z : EnvironmentSigma Ω) (X : Ω → S) :
    (inferInstance : MeasurableSpace (EnvironmentSample Ω Z × S)).comap (jointRead Z X) =
      Z.space ⊔ mS.comap X := by
  change ((inferInstance : MeasurableSpace (EnvironmentSample Ω Z)).comap Prod.fst ⊔
    mS.comap Prod.snd).comap (jointRead Z X) = _
  rw [MeasurableSpace.comap_sup,MeasurableSpace.comap_comp,MeasurableSpace.comap_comp]
  change (inferInstance : MeasurableSpace (EnvironmentSample Ω Z)).comap (environmentRead Z) ⊔
    mS.comap X = _
  rw [environment_read_comap]

private theorem environment_read_measurable {Ω : Type} [mΩ : MeasurableSpace Ω]
    (Z : EnvironmentSigma Ω) (hZ : Z.space ≤ mΩ) :
    @Measurable Ω (EnvironmentSample Ω Z) mΩ (environmentMeasurableSpace Z) (environmentRead Z) := by
  have hle : (environmentMeasurableSpace Z).comap (environmentRead Z) ≤ mΩ :=
    (environment_read_comap Z).symm ▸ hZ
  exact Measurable.of_comap_le hle

set_option maxHeartbeats 1800000 in
theorem joint_read_preserving {Ω S : Type} [mΩ : MeasurableSpace Ω] [mS : MeasurableSpace S]
    (Z : EnvironmentSigma Ω) (hZ : Z.space ≤ mΩ) (μ : @Measure Ω mΩ) [IsProbabilityMeasure μ]
    (X : Ω → S) (hX : @Measurable Ω S mΩ mS X) (hInd : Indep Z.space (mS.comap X) μ) :
    @MeasurePreserving Ω (EnvironmentSample Ω Z × S) mΩ inferInstance
      (jointRead Z X) μ ((μ.map (environmentRead Z)).prod (μ.map X)) := by
  have hEnv := @environment_read_measurable Ω mΩ Z hZ
  have hind : IndepFun (environmentRead Z) X μ := by
    change Indep ((inferInstance : MeasurableSpace (EnvironmentSample Ω Z)).comap (environmentRead Z))
      (mS.comap X) μ
    rwa [environment_read_comap]
  have hMap : μ.map (jointRead Z X) = (μ.map (environmentRead Z)).prod (μ.map X) :=
    (indepFun_iff_map_prod_eq_prod_map_map (μ := μ) (f := environmentRead Z) (g := X)
      hEnv.aemeasurable hX.aemeasurable).mp hind
  exact ⟨hEnv.prodMk hX,hMap⟩

private def environmentAction {Ω : Type} {V : Type} {T : SimpleGraph V}
    (Z : EnvironmentSigma Ω) (τ : (T ≃g T) → Ω → Ω) (e : T ≃g T) :
    EnvironmentSample Ω Z → EnvironmentSample Ω Z := fun x => ⟨τ e x.sample⟩

private theorem environment_action_preserving {Ω V : Type} [mΩ : MeasurableSpace Ω]
    {T : SimpleGraph V} (Z : EnvironmentSigma Ω) (hZ : Z.space ≤ mΩ) (μ : @Measure Ω mΩ)
    (τ : (T ≃g T) → Ω → Ω) (hτ : ∀ e, MeasurePreserving (τ e) μ μ)
    (hτZ : ∀ e, @Measurable Ω Ω Z.space Z.space (τ e)) :
    Environment (μ.map (environmentRead Z)) (environmentAction Z τ) := by
  have hr := @environment_read_measurable Ω mΩ Z hZ
  intro e
  have he : Measurable (environmentAction Z τ e) := .of_comap_le (by
    change (Z.space.comap EnvironmentSample.sample).comap (environmentAction Z τ e) ≤
      Z.space.comap EnvironmentSample.sample
    rw [MeasurableSpace.comap_comp]
    change Z.space.comap (τ e ∘ EnvironmentSample.sample) ≤ Z.space.comap EnvironmentSample.sample
    rw [← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono (hτZ e).comap_le)
  refine ⟨he,?_⟩
  apply Measure.ext
  intro A hA
  calc
    _ = (μ.map (environmentRead Z)) (environmentAction Z τ e ⁻¹' A) := Measure.map_apply he hA
    _ = μ (environmentRead Z ⁻¹' (environmentAction Z τ e ⁻¹' A)) := Measure.map_apply hr (he hA)
    _ = μ (τ e ⁻¹' (environmentRead Z ⁻¹' A)) := rfl
    _ = (μ.map (τ e)) (environmentRead Z ⁻¹' A) := (Measure.map_apply (hτ e).measurable (hr hA)).symm
    _ = μ (environmentRead Z ⁻¹' A) := congrArg (fun ν : Measure Ω => ν (environmentRead Z ⁻¹' A))
      (hτ e).map_eq
    _ = _ := (Measure.map_apply hr hA).symm

/-- F.3 on an ambient probability space with an arbitrary stable independent
sub-σ-field. `f` is the field extended by zero off its legal slices. The
Dirichlet form is evaluated on a measurable joint representative, so spin
insertions act on the spin coordinate with the environment held fixed. -/
def EnvironmentCoercivity : Prop :=
  ∃ ε : ℕ → ℝ, Tendsto ε atTop (𝓝 0) ∧ ∀ᶠ d : ℕ in atTop,
    ∀ (V Ω : Type) [mΩ : MeasurableSpace Ω] (T : SimpleGraph V) (N : V → Fin d → V) (o : V)
      (Z : EnvironmentSigma Ω), Z.space ≤ mΩ → ∀ (μ : @Measure Ω mΩ) [IsProbabilityMeasure μ]
      (X : Ω → V → Bool), @Measurable Ω (V → Bool) mΩ inferInstance X →
      Indep Z.space ((inferInstance : MeasurableSpace (V → Bool)).comap X) μ →
      ∀ (τ : (T ≃g T) → Ω → Ω), (∀ e, MeasurePreserving (τ e) μ μ) →
      (∀ e, @Measurable Ω Ω Z.space Z.space (τ e)) →
      (∀ e, ∀ᵐ x ∂μ, X (τ e x) = X x ∘ e.symm) →
      ∀ l : ℝ, 0 < l → l ≤ 1.05 → T.IsTree → TreePorts T N →
      (∀ v, (T.neighborSet v).ncard = d) →
      let σ := μ.map X
      let ρ := μ.map (environmentRead Z)
      let J := jointRead Z X
      TreeMarkovLaw T d σ l → Adjacency ρ (environmentAction Z τ) N o →
      ∀ f : V → Ω → ℝ,
        (∀ i, Measurable[Z.space ⊔ (inferInstance : MeasurableSpace (V → Bool)).comap X] (f i)) →
        (∀ i x, X x ∉ Table.spinFree N i → f i x = 0) →
        (∀ e i, ∀ᵐ x ∂μ, f (e i) (τ e x) = f i x) →
        MemLp (f o) 2 ((σ (Table.spinFree N o))⁻¹ • μ.restrict (J ⁻¹' vacancy N o)) →
        (∃ g : V → (EnvironmentSample Ω Z × (V → Bool)) → ℝ,
          (∀ i, Measurable (zeroExtend N g i)) ∧ (∀ i, zeroExtend N g i ∘ J = f i)) ∧
        ∀ g : V → (EnvironmentSample Ω Z × (V → Bool)) → ℝ,
          (∀ i, Measurable (zeroExtend N g i)) → (∀ i, zeroExtend N g i ∘ J = f i) →
          Summable (DirichletSite T N ρ σ l g o) →
            let p := σ.real {x | x o = true}
            let πroot := conditioned N ρ σ o
            let E := p * ∫ x, (zeroExtend N g o x)^2 ∂πroot
            let H := p * ∑' z, DirichletSite T N ρ σ l g o z
            let K := (1+l)*E + H + p*l*(∑ i,
              ∫ x, zeroExtend N g o x * zeroExtend N g (N o i) x ∂πroot)
            (1+l-ε d)*E + (1-ε d)*H - (2*Real.sqrt l+ε d)*Real.sqrt (E*H) ≤ K ∧
            (E+H)/4 ≤ (1+l-ε d)*E + (1-ε d)*H - (2*Real.sqrt l+ε d)*Real.sqrt (E*H)

theorem environmentCoercivity : EnvironmentCoercivity := by
  obtain ⟨ε,hε,_,h⟩ := theorem132_root
  refine ⟨ε,hε,?_⟩
  filter_upwards [h] with d hroot
  intro V Ω mΩ T N o Z hZ μ hμ X hX hInd τ hτ hτZ hSpin l hl hl' htree hports hreg σ ρ J
    hLaw hAdj f hmeas hzero heq hLp
  haveI := BranchHeap.ports_countable hports htree.1
  have hp : MeasurePreserving J μ (ρ.prod σ) :=
    @joint_read_preserving Ω (V → Bool) mΩ inferInstance Z hZ μ hμ X hX hInd
  have henv : Environment ρ (environmentAction Z τ) :=
    @environment_action_preserving Ω V mΩ T Z hZ μ τ hτ hτZ
  have hEnvRead : Measurable (environmentRead Z) := measurable_fst.comp hp.measurable
  letI : IsProbabilityMeasure ρ := isProbabilityMeasure_map hEnvRead.aemeasurable
  letI : IsProbabilityMeasure σ := isProbabilityMeasure_map hX.aemeasurable
  have hcondition : (((σ (Table.spinFree N o))⁻¹ • μ.restrict (J ⁻¹' vacancy N o)).map J) =
      conditioned N ρ σ o := by
    rw [Measure.map_smul,← Measure.restrict_map hp.measurable (vacancy_measurable N o),hp.map_eq,conditioned]
  have hrepr (i : V) : ∃ g : EnvironmentSample Ω Z × (V → Bool) → ℝ,
      Measurable g ∧ f i = g ∘ J := by
    apply Measurable.exists_eq_measurable_comp
    rw [show (inferInstance : MeasurableSpace (EnvironmentSample Ω Z × (V → Bool))).comap J =
      Z.space ⊔ (inferInstance : MeasurableSpace (V → Bool)).comap X from joint_read_comap Z X]
    exact hmeas i
  constructor
  · choose g hg hfg using hrepr
    refine ⟨g,fun i => (hg i).indicator (vacancy_measurable N i),?_⟩
    intro i
    funext x
    have hx := congrFun (hfg i) x
    change f i x = g i (J x) at hx
    by_cases hlegal : X x ∈ Table.spinFree N i
    · change zeroExtend N g i (J x) = f i x
      rw [zeroExtend,Set.indicator_of_mem (show J x ∈ vacancy N i from hlegal),← hx]
    change zeroExtend N g i (J x) = f i x
    rw [zeroExtend,Set.indicator_of_not_mem (show J x ∉ vacancy N i from hlegal),hzero i x hlegal]
  intro g hg hfg hsum
  have hMove (e : T ≃g T) : Measurable (move (environmentAction Z τ) e) :=
    ((henv e).measurable.comp measurable_fst).prodMk
      (measurable_pi_lambda _ fun _ => (measurable_pi_apply _).comp measurable_snd)
  have hequiv (e : T ≃g T) (i : V) : ∀ᵐ y ∂ρ.prod σ,
      zeroExtend N g (e i) (move (environmentAction Z τ) e y) = zeroExtend N g i y := by
    rw [← hp.map_eq]
    apply (ae_map_iff hp.measurable.aemeasurable
      (measurableSet_eq_fun ((hg (e i)).comp (hMove e)) (hg i))).mpr
    filter_upwards [hSpin e,heq e i] with x hx hxf
    have hJ : J (τ e x) = move (environmentAction Z τ) e (J x) := Prod.ext rfl hx
    calc
      _ = zeroExtend N g (e i) (J (τ e x)) := congrArg _ hJ.symm
      _ = f (e i) (τ e x) := congrFun (hfg (e i)) (τ e x)
      _ = f i x := hxf
      _ = zeroExtend N g i (J x) := (congrFun (hfg i) x).symm
  have hLp' : MemLp (zeroExtend N g o) 2 (conditioned N ρ σ o) := by
    rw [← hcondition,memLp_map_measure_iff (hg o).aestronglyMeasurable hp.measurable.aemeasurable,hfg o]
    exact hLp
  have hLpRoot : MemLp (g o) 2 (conditioned N ρ σ o) := by
    refine MemLp.ae_eq ?_ hLp'
    unfold conditioned
    apply Measure.ae_smul_measure
    filter_upwards [ae_restrict_mem (vacancy_measurable N o)] with x hx
    exact Set.indicator_of_mem hx _
  exact (hroot T N o σ ρ (environmentAction Z τ) l htree hports hreg hl hl' hLaw henv hAdj
    g hg hLpRoot hequiv hsum).2

end
end HC_RRG

#print axioms HC_RRG.environmentCoercivity
