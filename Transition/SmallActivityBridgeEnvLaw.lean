import Transition.SmallActivityBridgeEnvRecord
import Mathlib.MeasureTheory.Integral.Prod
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

variable [Countable V] [IsProbabilityMeasure ρ] [IsProbabilityMeasure σ]

def law (N : V → Fin d → V) (F : V → World Ω V → ℝ) (ρ : Measure Ω) (σ : Measure (V → Bool)) :=
  (ρ.prod σ).map (observe N F)

theorem law_prob (N : V → Fin d → V) (hf : ∀ v, Measurable (F v)) :
    IsProbabilityMeasure (law N F ρ σ) :=
  isProbabilityMeasure_map (observe_measurable N hf).aemeasurable

theorem law_spins (N : V → Fin d → V) (hf : ∀ v, Measurable (F v)) :
    (law N F ρ σ).map spins = σ := by
  rw [law,Measure.map_map spins_continuous.measurable (observe_measurable N hf),
    show spins ∘ observe N F = Prod.snd from rfl,Measure.map_snd_prod,measure_univ,one_smul]

theorem prod_restrict (ρ : Measure Ω) [IsProbabilityMeasure ρ]
    (σ : Measure (V → Bool)) [IsProbabilityMeasure σ] (A : Set (V → Bool)) :
    (ρ.prod σ).restrict (Prod.snd ⁻¹' A) = ρ.prod (σ.restrict A) := by
  rw [← Set.univ_prod,← Measure.prod_restrict,Measure.restrict_univ]

theorem prod_smul (ρ : Measure Ω) [IsProbabilityMeasure ρ]
    (τ : Measure (V → Bool)) [IsFiniteMeasure τ] (l : ℝ) :
    ρ.prod (ENNReal.ofReal l • τ) = ENNReal.ofReal l • ρ.prod τ := by
  haveI : IsFiniteMeasure (ENNReal.ofReal l • τ) := by
    constructor
    rw [Measure.smul_apply,smul_eq_mul]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)
  apply Measure.prod_eq
  intro S U _ _
  rw [Measure.smul_apply,Measure.prod_prod,Measure.smul_apply,smul_eq_mul,smul_eq_mul,mul_left_comm]

theorem prod_db (hN : TreePorts T N) (hg : TreeGibbs T σ l) (hl : 0 < l) (v : V) :
    (ρ.prod σ).restrict (Prod.snd ⁻¹' {s | s v = true}) =
      ENNReal.ofReal l • ((ρ.prod σ).restrict (Prod.snd ⁻¹' spinFree N v)).map (tick N v) := by
  rw [prod_restrict,prod_restrict,spinDB hN hg hl,prod_smul,tick,
    ← Measure.map_prod_map _ _ measurable_id (spinToggle_measurable N v),Measure.map_id]

theorem law_db (hN : TreePorts T N) (hg : TreeGibbs T σ l) (hl : 0 < l)
    (hf : ∀ v, Measurable (F v)) (v : V) : MeasureDB N v (law N F ρ σ) l := by
  have hm := observe_measurable N hf
  rw [MeasureDB,law,Measure.restrict_map hm (occupied_measurable _),
    Measure.restrict_map hm (free_measurable _ _),
    show observe N F ⁻¹' occupiedSet v = Prod.snd ⁻¹' {s | s v = true} from rfl,
    show observe N F ⁻¹' freeSet N v = Prod.snd ⁻¹' spinFree N v from rfl,
    prod_db hN hg hl,Measure.map_smul,
    Measure.map_map hm (tick_measurable N v),Measure.map_map (shift_continuous _).measurable hm]
  rfl

theorem consistent_closed (N : V → Fin d → V) : IsClosed {t | Consistent N t} := by
  have he (t : Record V) : Consistent N t ↔
      (∀ L M, Identical L M t → after L t = after M t) ∧
      (∀ L u, shift u (shift u (after L t)) = after L t) ∧
      (∀ L u, flag u (shift u (after L t)) = freeIndicator N u (after L t)) ∧
      (∀ L u j, u ≠ j → (shift u (after L t)).1 j [] = (after L t).1 j []) ∧
      (∀ L u, freeIndicator N u (after L t) * (after L t).2 u [] = (after L t).2 u []) :=
    ⟨fun h => ⟨h.lists,h.involution,h.spin,h.fixed,h.support⟩,
      fun h => ⟨h.1,h.2.1,h.2.2.1,h.2.2.2.1,h.2.2.2.2⟩⟩
  simp only [he,Set.setOf_and,Set.setOf_forall]
  refine IsClosed.inter ?_ (IsClosed.inter ?_ (IsClosed.inter ?_ (IsClosed.inter ?_ ?_)))
  · exact isClosed_iInter fun L => isClosed_iInter fun M => identity_closed L M
  · exact isClosed_iInter fun L => isClosed_iInter fun u => isClosed_eq
      ((shift_continuous u).comp ((shift_continuous u).comp (after_continuous L))) (after_continuous L)
  · exact isClosed_iInter fun L => isClosed_iInter fun u => isClosed_eq
      ((flag_continuous u).comp ((shift_continuous u).comp (after_continuous L)))
      ((free_continuous N u).comp (after_continuous L))
  · refine isClosed_iInter fun L => isClosed_iInter fun u => isClosed_iInter fun j =>
      isClosed_iInter fun _ => ?_
    apply isClosed_eq <;> simp only [shift,after] <;> fun_prop
  refine isClosed_iInter fun L => isClosed_iInter fun u => ?_
  have hc : Continuous (fun x : Record V => (after L x).2 u []) := by unfold after;fun_prop
  exact isClosed_eq (((free_continuous N u).comp (after_continuous L)).mul hc) hc

theorem law_rev (hN : TreePorts T N) (hg : TreeGibbs T σ l) (hl : 0 < l)
    (hf : ∀ v, Measurable (F v)) (hs : Supported N F) : Reversible N (law N F ρ σ) l := by
  refine ⟨hl,?_,law_db hN hg hl hf⟩
  have hp : ∀ᵐ x ∂ρ.prod σ, Valid N x.2 := by
    apply ae_of_ae_map measurable_snd.aemeasurable
    rw [Measure.map_snd_prod,measure_univ,one_smul]
    exact spinSupport hN hg hl
  unfold law
  rw [ae_map_iff (observe_measurable N hf).aemeasurable (consistent_closed N).measurableSet]
  exact hp.mono fun x hx => observe_consistent hN hx hs
end Env
end
end Transition.Table
#print axioms Transition.Table.Env.law_rev
