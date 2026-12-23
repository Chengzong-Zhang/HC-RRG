import Transition.SmallActivityBridgeEnvLaw
import Transition.BranchHeapPreserving
namespace Transition.Table
noncomputable section
open Classical P8Hardcore Finset Filter
open scoped Topology
set_option maxHeartbeats 1000000
variable {V : Type} {B : ℝ}
open Spread Local Band Empirical MeasureTheory BranchPosterior SimpleGraph
variable {d : ℕ} {N : V → Fin d → V} {o : V} {T : SimpleGraph V}
  {a : Forward N} {ν : Measure (Record V)} {μ : Measure (V → Bool)} {l p q : ℝ}
open BranchFiltration
variable {v : V} {i : Fin d}
open BranchHeap
open scoped ENNReal InnerProductSpace
variable {D U : Set V} {f g : Record V → ℝ} {A : Set (Record V)}
variable {e : T ≃g T} {w z : V}

namespace Env
variable {Ω : Type} [MeasurableSpace Ω] {ρ : Measure Ω} {σ : Measure (V → Bool)}
variable {F : V → World Ω V → ℝ} {x : World Ω V} {s : V → Bool}

variable {τ : (T ≃g T) → Ω → Ω}

def move (τ : (T ≃g T) → Ω → Ω) (e : T ≃g T) : World Ω V → World Ω V :=
  Prod.map (τ e) (fun s : V → Bool => s ∘ e.symm)

def Equivariant (ρ : Measure Ω) (σ : Measure (V → Bool)) (τ : (T ≃g T) → Ω → Ω)
    (F : V → World Ω V → ℝ) :=
  ∀ (e : T ≃g T) v, ∀ᵐ x ∂ρ.prod σ, F (e v) (move τ e x) = F v x

def Environment (ρ : Measure Ω) (τ : (T ≃g T) → Ω → Ω) :=
  ∀ e, MeasurePreserving (τ e) ρ ρ

theorem move_tick (hN : TreePorts T N) (τ : (T ≃g T) → Ω → Ω) (e : T ≃g T)
    (v : V) (x : World Ω V) :
    tick N (e v) (move τ e x) = move τ e (tick N v x) := by
  refine Prod.ext rfl (funext fun w => ?_)
  obtain ⟨w,rfl⟩ := e.surjective w
  change spinToggle N (e v) (x.2 ∘ e.symm) (e w) = spinToggle N v x.2 (e.symm (e w))
  rw [e.symm_apply_apply]
  by_cases hw : w = v
  · subst w
    have he : (∀ i, x.2 (e.symm (N (e v) i)) = false) ↔ ∀ i, x.2 (N v i) = false := by
      constructor
      · intro h i
        obtain ⟨j,hj⟩ := hN.complete _ _ (e.map_rel_iff.mpr (hN.adj v i))
        simpa only [hj,e.symm_apply_apply] using h j
      intro h i
      obtain ⟨j,hj⟩ := hN.complete _ _ (e.symm.map_rel_iff.mpr (hN.adj (e v) i))
      rw [e.symm_apply_apply] at hj
      rw [← hj];exact h j
    simp only [spinToggle,Function.update_self,Function.comp_apply,e.symm_apply_apply,he]
  simp [spinToggle,Function.update_of_ne (e.injective.ne hw),Function.update_of_ne hw]

theorem move_play (hN : TreePorts T N) (τ : (T ≃g T) → Ω → Ω) (e : T ≃g T)
    (L : List V) (x : World Ω V) :
    play N (L.map e) (move τ e x) = move τ e (play N L x) := by
  induction L generalizing x with
  | nil => rfl
  | cons v L ih => rw [List.map_cons,play,move_tick hN,ih,play]

variable [Countable V] [IsProbabilityMeasure ρ] [IsProbabilityMeasure σ]

theorem move_preserving (hT : T.IsTree) (hm : TreeMarkovLaw T d σ l) (hl : 0 < l)
    (hτ : Environment ρ τ) (e : T ≃g T) :
    MeasurePreserving (move τ e) (ρ.prod σ) (ρ.prod σ) := by
  have he := BranchHeap.markov_preserving hT hm hl e
  refine ⟨(hτ e).measurable.prodMap he.measurable,?_⟩
  rw [move,← Measure.map_prod_map _ _ (hτ e).measurable he.measurable,(hτ e).map_eq,he.map_eq]

theorem tick_ae (hN : TreePorts T N) (hg : TreeGibbs T σ l) (hl : 0 < l)
    {P : World Ω V → Prop} (hp : ∀ᵐ x ∂ρ.prod σ, P x) (v : V) :
    ∀ᵐ x ∂ρ.prod σ, P (tick N v x) := by
  let A : Set (World Ω V) := Prod.snd ⁻¹' spinFree N v
  let U : Set (World Ω V) := Prod.snd ⁻¹' {s | s v = true}
  have ha : MeasurableSet A := measurable_snd (spinFree_measurable N v)
  have hm : MeasurableSet {s : V → Bool | s v = true} := (show Measurable (fun s : V → Bool => s v) by fun_prop) (measurableSet_singleton true)
  have hu : MeasurableSet U := measurable_snd hm
  have ht : ∀ᵐ x ∂ρ.prod σ, Valid N x.2 := by
    apply ae_of_ae_map measurable_snd.aemeasurable
    rw [Measure.map_snd_prod,measure_univ,one_smul]
    exact spinSupport hN hg hl
  have h₁ : ∀ᵐ x ∂(ρ.prod σ).restrict A, P (tick N v x) := by
    apply ae_of_ae_map (tick_measurable N v).aemeasurable
    rw [← Measure.ae_smul_measure_iff (ENNReal.ofReal_pos.mpr hl).ne',
      ← (show (ρ.prod σ).restrict U = ENNReal.ofReal l • ((ρ.prod σ).restrict A).map (tick N v)
        from prod_db hN hg hl v)]
    exact ae_restrict_of_ae hp
  have h₂ : ∀ᵐ x ∂(ρ.prod σ).restrict U, P (tick N v x) := by
    apply ae_of_ae_map (tick_measurable N v).aemeasurable
    have he : tick N v ∘ tick N v =ᵐ[(ρ.prod σ).restrict A] id :=
      ae_restrict_of_ae (ht.mono fun x hx => hx.twice hN v)
    rw [show (ρ.prod σ).restrict U = _ from prod_db hN hg hl v,Measure.map_smul,
      Measure.map_map (tick_measurable _ _) (tick_measurable _ _),Measure.map_congr he,Measure.map_id]
    exact Measure.ae_smul_measure (ae_restrict_of_ae hp) _
  filter_upwards [hp,(ae_restrict_iff' ha).mp h₁,(ae_restrict_iff' hu).mp h₂] with x hx h₁ h₂
  by_cases h : x ∈ A
  · exact h₁ h
  by_cases h' : x ∈ U
  · exact h₂ h'
  have hv : x.2 v = false := Bool.eq_false_iff.mpr h'
  have he : tick N v x = x := by
    refine Prod.ext rfl ?_
    change spinToggle N v x.2 = _
    change ¬(x.2 v = false ∧ ∀ j, x.2 (N v j) = false) at h
    rw [spinToggle,decide_eq_false h,← hv,Function.update_eq_self]
  rwa [he]

theorem play_ae (hN : TreePorts T N) (hg : TreeGibbs T σ l) (hl : 0 < l)
    {P : World Ω V → Prop} (hp : ∀ᵐ x ∂ρ.prod σ, P x) (L : List V) :
    ∀ᵐ x ∂ρ.prod σ, P (play N L x) := by
  induction L with
  | nil => exact hp
  | cons v L ih => exact tick_ae hN hg hl (P:=fun x => P (play N L x)) ih v
end Env
end
end Transition.Table
#print axioms Transition.Table.Env.play_ae
