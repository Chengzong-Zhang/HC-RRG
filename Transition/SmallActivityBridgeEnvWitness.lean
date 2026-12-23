import Transition.SmallActivityBridgeEnvUniform
namespace Transition.Table.Env
noncomputable section
open Classical Band MeasureTheory SimpleGraph Filter
set_option maxHeartbeats 1000000
variable {V Ω : Type} [MeasurableSpace Ω] {d : ℕ} {N : V → Fin d → V}
  {T : SimpleGraph V} {l : ℝ} {σ : Measure (V → Bool)} {ρ : Measure Ω}

def unitField (Ω V : Type) (_ : V) (_ : World Ω V) : ℝ := 1

theorem unit_support (N : V → Fin d → V) :
    Supported N (zeroExtend N (unitField Ω V)) :=
  fun i x h => Set.indicator_of_not_mem (show x ∉ vacancy N i from h) _

theorem unit_action (hN : TreePorts T N) (τ : (T ≃g T) → Ω → Ω) :
    Equivariant ρ σ τ (zeroExtend N (unitField Ω V)) := by
  intro e v
  apply Eventually.of_forall
  intro x
  have he : move τ e x ∈ vacancy N (e v) ↔ x ∈ vacancy N v := by
    change ((x.2 ∘ e.symm) (e v) = false ∧ ∀ i, (x.2 ∘ e.symm) (N (e v) i) = false) ↔
      (x.2 v = false ∧ ∀ i, x.2 (N v i) = false)
    simp only [Function.comp_apply,e.symm_apply_apply]
    refine and_congr Iff.rfl ⟨?_,?_⟩
    · intro h i
      obtain ⟨j,hj⟩ := hN.complete _ _ (e.map_rel_iff.mpr (hN.adj v i))
      simpa only [hj,e.symm_apply_apply] using h j
    intro h i
    obtain ⟨j,hj⟩ := hN.complete _ _ (e.symm.map_rel_iff.mpr (hN.adj (e v) i))
    simp only [e.symm_apply_apply] at hj
    rw [← hj];exact h j
  simp only [zeroExtend,Set.indicator,unitField,he]

theorem unit_zero (hN : TreePorts T N) (o z : V) :
    DirichletSite T N ρ σ l (unitField Ω V) o z = 0 := by
  have he : insertion T N (zeroExtend N (unitField Ω V)) o z = 0 := by
    funext x
    rw [insertion]
    split
    · rename_i h
      have hh : tick N z x ∈ vacancy N o ↔ x ∈ vacancy N o := by
        have hne (i) : N o i ≠ z := fun hi => h.2.1 (hi ▸ hN.adj o i)
        change spinToggle N z x.2 ∈ spinFree N o ↔ x.2 ∈ spinFree N o
        simp only [spinFree,Set.mem_setOf_eq,spinToggle,Function.update_of_ne h.1,
          Function.update_of_ne (hne _)]
      simp [zeroExtend,Set.indicator,hh,unitField]
    rfl
  simp [DirichletSite,he]

theorem unit_positive (hT : T.IsTree) (hN : TreePorts T N) (hd : 3 ≤ d)
    (hl : 0 < l) [IsProbabilityMeasure σ] (hm : TreeMarkovLaw T d σ l)
    (ρ : Measure Ω) [IsProbabilityMeasure ρ] (o : V) :
    let g := unitField Ω V
    let τ := fun _ : T ≃g T => @id Ω
    Environment ρ τ ∧ Adjacency ρ τ N o ∧
    (∀ i, Measurable (zeroExtend N g i)) ∧ (∀ i, MemLp (g i) 2 (conditioned N ρ σ i)) ∧
    Equivariant ρ σ τ (zeroExtend N g) ∧ Summable (DirichletSite T N ρ σ l g o) ∧
    0 < occupation σ o * ∫ x, (zeroExtend N g o x)^2 ∂conditioned N ρ σ o := by
  intro g τ
  haveI := BranchHeap.ports_countable hN hT.1
  have hg := markov_gibbs (by omega) hN hT hl hm
  refine ⟨fun _ => MeasurePreserving.id _, trivial_adjacency hT hN hd ρ o,
    fun i => (measurable_const.indicator (vacancy_measurable N i)),?_,unit_action hN τ,?_,?_⟩
  · intro i
    haveI := conditioned_probability (ρ:=ρ) hN hg hl hm i
    exact memLp_const 1
  · have he : DirichletSite T N ρ σ l g o = 0 := funext fun z => unit_zero hN o z
    rw [he]
    exact summable_zero
  rw [conditioned_energy hN hg hl hm (unit_support N),energy]
  have he : (fun x : World Ω V => (zeroExtend N g o x)^2) =
      (vacancy N o).indicator (fun _ => (1:ℝ)) := by
    funext x
    by_cases h : x ∈ vacancy N o <;> simp [zeroExtend,Set.indicator,h,g,unitField]
  rw [he,integral_indicator (vacancy_measurable _ _),setIntegral_const,smul_eq_mul,mul_one,
    measureReal_def,vacancy,← Set.univ_prod,Measure.prod_prod,measure_univ,one_mul]
  exact mul_pos hl (vacancy_pos hN hg hl hm o)
end
end Transition.Table.Env
#print axioms Transition.Table.Env.unit_positive