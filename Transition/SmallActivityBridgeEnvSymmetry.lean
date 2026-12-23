import Transition.SmallActivityBridgeEnvMove
import Transition.SmallActivityBridgeConjugate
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
variable [Countable V] [IsProbabilityMeasure ρ] [IsProbabilityMeasure σ]

theorem observe_move (hN : TreePorts T N) (hg : TreeGibbs T σ l) (hl : 0 < l)
    (he : Equivariant ρ σ τ F) (e : T ≃g T) :
    ∀ᵐ x ∂ρ.prod σ, observe N F (move τ e x) = act e (observe N F x) := by
  have hp (v : V) (L : List V) := play_ae hN hg hl (he e v) L
  filter_upwards [ae_all_iff.mpr (fun v => ae_all_iff.mpr (hp v))] with x hx
  apply Prod.ext
  · funext i L
    have hh := move_play hN τ e (L.map e.symm) x
    rw [List.map_map,show (⇑e ∘ ⇑e.symm) = id from funext fun _ => e.apply_symm_apply _,List.map_id] at hh
    change (play N L (move τ e x)).2 i = _
    rw [hh]
    rfl
  funext i L
  have hh := move_play hN τ e (L.map e.symm) x
  rw [List.map_map,show (⇑e ∘ ⇑e.symm) = id from funext fun _ => e.apply_symm_apply _,List.map_id] at hh
  change F i (play N L (move τ e x)) = _
  rw [hh]
  have hy := hx (e.symm i) (L.map e.symm)
  rw [e.apply_symm_apply] at hy
  exact hy

theorem law_symmetric (hN : TreePorts T N) (hg : TreeGibbs T σ l) (hl : 0 < l)
    (hT : T.IsTree) (hm : TreeMarkovLaw T d σ l) (hτ : Environment ρ τ)
    (hf : ∀ v, Measurable (F v)) (he : Equivariant ρ σ τ F) :
    SymmetricLaw T (law N F ρ σ) := by
  intro e
  have hm' := move_preserving hT hm hl hτ e
  refine ⟨act_measurable _,?_⟩
  have h' : act e ∘ observe N F =ᵐ[ρ.prod σ] observe N F ∘ move τ e :=
    (show observe N F ∘ move τ e =ᵐ[ρ.prod σ] act e ∘ observe N F from
      observe_move hN hg hl he e).symm
  rw [law,Measure.map_map (act_measurable e) (observe_measurable N hf),
    Measure.map_congr h',← Measure.map_map (observe_measurable N hf) hm'.measurable,hm'.map_eq]

def Adjacency (ρ : Measure Ω) (τ : (T ≃g T) → Ω → Ω) (N : V → Fin d → V) (o : V) :=
  ∀ m : V → Ω → ℝ, (∀ v, Measurable (m v)) → (∀ v, MemLp (m v) 2 ρ) →
    (∀ (e : T ≃g T) v, ∀ᵐ x ∂ρ, m (e v) (τ e x) = m v x) →
      -(3*Real.sqrt d * ∫ x, (m o x)^2 ∂ρ) ≤ ∑ i, ∫ x, m o x * m (N o i) x ∂ρ

def liftMean (N : V → Fin d → V) (F : V → World Ω V → ℝ)
    (ρ : Measure Ω) (σ : Measure (V → Bool)) (v : V) :=
  proj (law N F ρ σ) Set.univ (mark v) ∘ observe N F

theorem liftMean_measurable (N : V → Fin d → V) (hf : ∀ v, Measurable (F v)) (v : V) :
    Measurable (liftMean N F ρ σ v) :=
  proj_measurable.comp (observe_measurable N hf)

theorem liftMean_move (hN : TreePorts T N) (hg : TreeGibbs T σ l) (hl : 0 < l)
    (hT : T.IsTree) (hm : TreeMarkovLaw T d σ l) (hτ : Environment ρ τ)
    (hf : ∀ v, Measurable (F v)) (he : Equivariant ρ σ τ F)
    (hb : ∀ v, MemLp (mark v) 2 (law N F ρ σ)) :
    Equivariant ρ σ τ (liftMean N F ρ σ) := by
  letI := law_prob (ρ:=ρ) (σ:=σ) N hf
  have hsym := law_symmetric hN hg hl hT hm hτ hf he
  intro e v
  filter_upwards [observe_move hN hg hl he e,ae_of_ae_map (observe_measurable N hf).aemeasurable
    (hsym.project_act e v (hb v) (hb (e v)))] with x hx hx'
  simp only [liftMean,Function.comp_apply,hx]
  exact hx'

end Env
end
end Transition.Table
#print axioms Transition.Table.Env.liftMean_move
