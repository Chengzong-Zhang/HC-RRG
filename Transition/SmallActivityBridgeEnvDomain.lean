import Transition.SmallActivityBridgeEnvUniform
namespace Transition.Table.Env
noncomputable section
open Classical Band MeasureTheory SimpleGraph Filter
open scoped ENNReal Topology
set_option maxHeartbeats 1000000
variable {V Ω : Type} [MeasurableSpace Ω] {d : ℕ} {N : V → Fin d → V}
  {T : SimpleGraph V} {l : ℝ} {σ : Measure (V → Bool)} {ρ : Measure Ω}
  {τ : (T ≃g T) → Ω → Ω} {g : V → World Ω V → ℝ}

theorem from_root (hT : T.IsTree) (hN : TreePorts T N) (hd : 3 ≤ d)
    (hl : 0 < l) [IsProbabilityMeasure σ] (hm : TreeMarkovLaw T d σ l)
    [IsProbabilityMeasure ρ] (hτ : Environment ρ τ) (he : Equivariant ρ σ τ (zeroExtend N g))
    {o : V} (hi : MemLp (g o) 2 (conditioned N ρ σ o)) (v : V) :
    MemLp (g v) 2 (conditioned N ρ σ v) := by
  haveI := BranchHeap.ports_countable hN hT.1
  have hg := markov_gibbs (by omega) hN hT hl hm
  have hr : MemLp (zeroExtend N g o) 2 (ρ.prod σ) := by
    apply (memLp_indicator_iff_restrict (vacancy_measurable N o)).mpr
    have hp := (ENNReal.toReal_pos_iff.mp (vacancy_pos hN hg hl hm o)).1
    have h := hi.smul_measure (measure_ne_top σ (spinFree N o))
    rwa [conditioned,smul_smul,ENNReal.mul_inv_cancel hp.ne' (measure_ne_top _ _),one_smul] at h
  have aux (i j : V) (P : T.Walk i j) (hh : MemLp (zeroExtend N g j) 2 (ρ.prod σ)) :
      MemLp (zeroExtend N g i) 2 (ρ.prod σ) := by
    induction P with
    | nil => exact hh
    | @cons x y z h P ih =>
      obtain ⟨e,hx,_⟩ := BranchHeap.swap_ends hT hN hd h
      have hv : MemLp (zeroExtend N g (e x)) 2 (ρ.prod σ) := by rw [hx];exact ih hh
      exact MemLp.ae_eq (he e x) (hv.comp_measurePreserving (move_preserving hT hm hl hτ e))
  have hp := (ENNReal.toReal_pos_iff.mp (vacancy_pos hN hg hl hm v)).1
  have hv : MemLp (g v) 2 ((ρ.prod σ).restrict (vacancy N v)) :=
    (memLp_indicator_iff_restrict (vacancy_measurable N v)).mp (aux v o (hT.1 v o).some hr)
  exact hv.smul_measure (ENNReal.inv_ne_top.mpr hp.ne')

def At132Root (d : ℕ) (ε : ℝ) : Prop :=
    ∀ {V Ω : Type} [MeasurableSpace Ω] (T : SimpleGraph V)
      (N : V → Fin d → V) (o : V) (σ : Measure (V → Bool)) [IsProbabilityMeasure σ]
      (ρ : Measure Ω) [IsProbabilityMeasure ρ] (τ : (T ≃g T) → Ω → Ω) (l : ℝ),
    T.IsTree → TreePorts T N → (∀ v, (T.neighborSet v).ncard = d) →
    0 < l → l ≤ 1.05 → TreeMarkovLaw T d σ l →
    (∀ e, MeasurePreserving (τ e) ρ ρ) →
    (∀ m : V → Ω → ℝ, (∀ i, Measurable (m i)) → (∀ i, MemLp (m i) 2 ρ) →
      (∀ (e : T ≃g T) i, ∀ᵐ ω ∂ρ, m (e i) (τ e ω) = m i ω) →
      -(3*Real.sqrt d * ∫ ω, (m o ω)^2 ∂ρ) ≤ ∑ j, ∫ ω, m o ω * m (N o j) ω ∂ρ) →
    ∀ g : V → (Ω × (V → Bool)) → ℝ,
    (∀ i, Measurable (zeroExtend N g i)) →
    MemLp (g o) 2 (conditioned N ρ σ o) →
    (∀ (e : T ≃g T) i, ∀ᵐ x ∂ρ.prod σ,
      zeroExtend N g (e i) (τ e x.1, x.2 ∘ e.symm) = zeroExtend N g i x) →
    Summable (DirichletSite T N ρ σ l g o) →
      let p := σ.real {x | x o = true}
      let μ := conditioned N ρ σ o
      let E := p * ∫ x, (zeroExtend N g o x)^2 ∂μ
      let H := p * ∑' z, DirichletSite T N ρ σ l g o z
      let K := (1+l)*E + H +
        p*l*(∑ i, ∫ x, zeroExtend N g o x * zeroExtend N g (N o i) x ∂μ)
      IsProbabilityMeasure μ ∧
      (1+l-ε)*E + (1-ε)*H - (2*Real.sqrt l+ε)*Real.sqrt (E*H) ≤ K ∧
      (E+H)/4 ≤ (1+l-ε)*E + (1-ε)*H - (2*Real.sqrt l+ε)*Real.sqrt (E*H)

def Uniform132Root : Prop :=
  ∃ r : ℕ → ℝ, Tendsto r atTop (𝓝 0) ∧ (∀ d, 0 < r d ∧ r d ≤ 1/100) ∧
    ∀ᶠ d in atTop, At132Root d (r d)


theorem theorem132_root : Uniform132Root := by
  obtain ⟨r,hr,hp,h⟩ := theorem132_uniform
  refine ⟨r,hr,hp,?_⟩
  filter_upwards [h,eventually_ge_atTop 3] with d h' hd
  intro V Ω _ T N o σ _ ρ _ τ l ht hN hreg hl hu hm hτ ha g hf hi he hD
  exact h' T N o σ ρ τ l ht hN hreg hl hu hm hτ ha g hf
    (from_root ht hN hd hl hm hτ he hi) he hD
end
end Transition.Table.Env
#print axioms Transition.Table.Env.theorem132_root