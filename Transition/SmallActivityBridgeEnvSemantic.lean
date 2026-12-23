import Transition.SmallActivityBridgeEnvSlice
import Transition.SmallActivityBridgeEnvTheorem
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

def zeroExtend (N : V → Fin d → V) (g : V → World Ω V → ℝ) (v : V) :=
  (vacancy N v).indicator (g v)

theorem zeroExtend_mem (hN : TreePorts T N) (hg : TreeGibbs T σ l) (hl : 0 < l)
    (hm : TreeMarkovLaw T d σ l) (hi : ∀ v, MemLp (F v) 2 (conditioned N ρ σ v)) (v : V) :
    MemLp (zeroExtend N F v) 2 (ρ.prod σ) := by
  apply (memLp_indicator_iff_restrict (vacancy_measurable N v)).mpr
  have hp := (ENNReal.toReal_pos_iff.mp (vacancy_pos hN hg hl hm v)).1
  have h := (hi v).smul_measure (measure_ne_top σ (spinFree N v))
  rwa [conditioned,smul_smul,ENNReal.mul_inv_cancel hp.ne' (measure_ne_top _ _),one_smul] at h

def DirichletSite (T : SimpleGraph V) (N : V → Fin d → V) (ρ : Measure Ω)
    (σ : Measure (V → Bool)) (l : ℝ) (F : V → World Ω V → ℝ) (v z : V) :=
  l * ∫ x, insertion T N (zeroExtend N F) v z x ∂conditioned N ρ σ v

theorem trivial_adjacency (hT : T.IsTree) (hN : TreePorts T N) (hd : 3 ≤ d)
    (ρ : Measure Ω) (o : V) : Adjacency ρ (fun _ : T ≃g T => id) N o := by
  intro m _ _ he
  refine le_trans (neg_nonpos.mpr (mul_nonneg (by positivity)
    (integral_nonneg fun _ => sq_nonneg _))) (sum_nonneg fun j _ => ?_)
  obtain ⟨e,ho,_⟩ := swap_ends hT hN hd (hN.adj o j)
  have h := he e o
  rw [ho] at h
  exact integral_nonneg_of_ae (h.mono fun x hx => by
    change 0 ≤ m o x * m (N o j) x
    rw [show m (N o j) x = m o x from hx]
    exact mul_self_nonneg _)

def Semantic132 : Prop :=
  ∀ ε : ℝ, 0 < ε → ε ≤ 1/100 → ∀ᶠ d : ℕ in atTop,
    ∀ {V Ω : Type} [Countable V] [MeasurableSpace Ω] (T : SimpleGraph V)
      (N : V → Fin d → V) (o : V) (σ : Measure (V → Bool)) [IsProbabilityMeasure σ]
      (ρ : Measure Ω) [IsProbabilityMeasure ρ] (τ : (T ≃g T) → Ω → Ω) (l : ℝ),
    T.IsTree → TreePorts T N → (∀ v, (T.neighborSet v).ncard = d) →
    0 < l → l ≤ 1.05 → TreeGibbs T σ l → TreeMarkovLaw T d σ l →
    (∀ e, MeasurePreserving (τ e) ρ ρ) →
    (∀ m : V → Ω → ℝ, (∀ i, Measurable (m i)) → (∀ i, MemLp (m i) 2 ρ) →
      (∀ (e : T ≃g T) i, ∀ᵐ ω ∂ρ, m (e i) (τ e ω) = m i ω) →
      -(3*Real.sqrt d * ∫ ω, (m o ω)^2 ∂ρ) ≤ ∑ j, ∫ ω, m o ω * m (N o j) ω ∂ρ) →
    ∀ g : V → (Ω × (V → Bool)) → ℝ,
    (∀ i, Measurable (zeroExtend N g i)) →
    (∀ i, MemLp (g i) 2 (conditioned N ρ σ i)) →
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

theorem theorem132_semantic : Semantic132 := by
  intro ε hε hε'
  filter_upwards [theorem132_proved ε hε hε'] with d hd
  intro V Ω _ _ T N o σ _ ρ _ τ l hT hN hreg hl hu hg hm hτ ha g hf hi he ht
  have hs : Supported N (zeroExtend N g) := fun i x h =>
    Set.indicator_of_not_mem (show x ∉ vacancy N i from h) _
  have hq : charge T N ρ σ l (zeroExtend N g) o =
      fun z => occupation σ o * DirichletSite T N ρ σ l g o z :=
    funext fun z => (conditioned_charge (ρ:=ρ) (o:=o) (F:=zeroExtend N g) hN hg hl hm z).symm
  have ht' : Summable (charge T N ρ σ l (zeroExtend N g) o) := by
    rw [hq]
    exact ht.mul_left _
  have hH : occupation σ o * ∑' z, DirichletSite T N ρ σ l g o z =
      second T N ρ σ l (zeroExtend N g) o := by rw [second,hq,tsum_mul_left]
  have hh := hd T N o σ ρ τ l hT hN hreg hl hu hg hm hτ ha (zeroExtend N g)
    hs hf he (zeroExtend_mem hN hg hl hm hi) ht'
  dsimp only
  refine ⟨conditioned_probability hN hg hl hm o,?_⟩
  simp only [← show occupation σ o = σ.real {x | x o = true} from rfl,
    conditioned_energy hN hg hl hm hs,hH,conditioned_bonds hN hg hl hm hs]
  rw [add_right_comm ((1+l)*energy ρ σ l (zeroExtend N g) o) (second T N ρ σ l (zeroExtend N g) o)]
  exact hh
end Env
end
end Transition.Table
#print axioms Transition.Table.Env.theorem132_semantic
