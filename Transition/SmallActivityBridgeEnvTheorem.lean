import Transition.SmallActivityBridgeEnvClip
import Transition.SmallActivityBridgeSymmetricBound
import Transition.SmallActivityBridgeEnvSpectral
import Transition.SmallActivityBridgeEnvEnergy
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

theorem observed_bounded (hf : ∀ v, Measurable (F v)) (hb : ∀ v x, |F v x| ≤ B)
    (N : V → Fin d → V) : ∀ᵐ t ∂law N F ρ σ, Bounded B t := by
  have hm : MeasurableSet {t : Record V | Bounded B t} := by
    simp only [Bounded,Set.setOf_forall]
    refine MeasurableSet.iInter fun v => MeasurableSet.iInter fun L => ?_
    exact measurableSet_le (show Measurable (fun t : Record V => |t.2 v L|) by fun_prop)
      measurable_const
  rw [law,ae_map_iff (observe_measurable N hf).aemeasurable hm]
  exact Eventually.of_forall fun x v L => hb _ _

theorem bound (hN : TreePorts T N) (hg : TreeGibbs T σ l) (hl : 0 < l)
    (hT : T.IsTree) (hm : TreeMarkovLaw T d σ l) (hu : l ≤ 1.05) {ε : ℝ}
    (hc : Coefficients d ε) (hreg : ∀ v, (T.neighborSet v).ncard = d)
    (hf : ∀ v, Measurable (F v)) (hs : Supported N F) (hτ : Environment ρ τ)
    (he : Equivariant ρ σ τ F) (ha : Adjacency ρ τ N o)
    (hi : ∀ v, MemLp (F v) 2 (ρ.prod σ)) (hb : ∀ v x, |F v x| ≤ B)
    (ht : Summable (charge T N ρ σ l F o)) :
    (1+l-ε)*energy ρ σ l F o + (1-ε)*second T N ρ σ l F o -
      (2*Real.sqrt l+ε)*Real.sqrt (energy ρ σ l F o * second T N ρ σ l F o) ≤
        quadratic T N ρ σ l F o := by
  let ν := law N F ρ σ
  letI : IsProbabilityMeasure ν := law_prob N hf
  have hs' := spectral hN hg hl hT hm hu hc hf hτ he ha (mark_square hf hi)
  obtain ⟨a⟩ := hN.forward
  obtain ⟨p,q,_,hM⟩ := markov_model (by have := hc.1;omega) hN hT hl hm a
  obtain ⟨hdec,r,hr',htr,hc',h₁,h₂⟩ := hc.2 l q hl hu hM.pos hM.lt hM.fix
  have hm' : Mixing T N a ν l p q :=
    ⟨law_rev hN hg hl hf hs,by rw [show ν.map spins = σ from law_spins N hf];exact hM,hdec⟩
  have hsym := law_symmetric hN hg hl hT hm hτ hf he
  have hh := observed_bounded (ρ:=ρ) (σ:=σ) hf hb N
  have heq : toll T N ν l o = charge T N ρ σ l F o := funext fun z => charge_eq hf
  have ht' : Summable (toll T N ν l o) := heq.symm ▸ ht
  have h₃ := hm'.symmetric_bound hc.1 hreg hu htr hr' (show 0 ≤ 3*Real.sqrt d by positivity) hh ht' hsym hs'
  have h₄ := (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (cost_lower d) hl.le)
    (pow_nonneg (sub_nonneg.mpr hM.lt.le) (d-1))).trans hc'
  have h₅ := edge_relax (tableEnergy_nn hl.le ν o) (tableH_nn T N ν l o) h₄ h₁ h₂ h₃
  have hH : tableH T N ν l o = second T N ρ σ l F o := by rw [tableH,heq];rfl
  rw [tableK_eq hh ht',hH] at h₅
  unfold ν at h₅
  rw [energy_eq hf,bonds_eq hf hi] at h₅
  exact h₅
theorem energy_nonneg (hl : 0 ≤ l) : 0 ≤ energy ρ σ l F o :=
  mul_nonneg hl (integral_nonneg fun t => sq_nonneg _)

theorem increase_second {E H H' A ε : ℝ} (hl : 0 < l) (he : 0 ≤ E) (hε : 0 ≤ ε)
    (hh : H' ≤ H) (ha : (1+l-ε)*E + (1-ε)*H' - (2*Real.sqrt l+ε)*Real.sqrt (E*H') ≤
      (1+l)*E+A+H') :
    (1+l-ε)*E + (1-ε)*H - (2*Real.sqrt l+ε)*Real.sqrt (E*H) ≤ (1+l)*E+A+H := by
  have h₁ := mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hh he))
    (show 0 ≤ 2*Real.sqrt l+ε by positivity)
  linarith only [ha,h₁,mul_le_mul_of_nonneg_left hh hε]

theorem coercive (hN : TreePorts T N) (hg : TreeGibbs T σ l) (hl : 0 < l)
    (hT : T.IsTree) (hm : TreeMarkovLaw T d σ l) (hu : l ≤ 1.05) {ε : ℝ}
    (hc : Coefficients d ε) (hε : 0 ≤ ε) (hreg : ∀ v, (T.neighborSet v).ncard = d)
    (hf : ∀ v, Measurable (F v)) (hs : Supported N F) (hτ : Environment ρ τ)
    (he : Equivariant ρ σ τ F) (ha : Adjacency ρ τ N o)
    (hi : ∀ v, MemLp (F v) 2 (ρ.prod σ))
    (ht : Summable (charge T N ρ σ l F o)) :
    (1+l-ε)*energy ρ σ l F o + (1-ε)*second T N ρ σ l F o -
      (2*Real.sqrt l+ε)*Real.sqrt (energy ρ σ l F o * second T N ρ σ l F o) ≤
        quadratic T N ρ σ l F o := by
  have h₀ (n) : Equivariant ρ σ τ (clipped F n) :=
    fun e v => (he e v).mono fun _ h => congrArg (cut n) h
  let H := second T N ρ σ l F o
  have hE := clipped_energy (v:=o) (l:=l) hf hi
  have hA := clipped_bonds (v:=o) (N:=N) hf hi
  refine le_of_tendsto_of_tendsto'
    (((hE.const_mul (1+l-ε)).add_const ((1-ε)*H)).sub
      ((hE.mul_const H).sqrt.const_mul (2*Real.sqrt l+ε)))
    (((hE.const_mul (1+l)).add (hA.const_mul (l^2))).add_const H) ?_
  intro n
  obtain ⟨ht',hh⟩ := clipped_second hN hg hl hf hs hi ht n
  have hb := bound hN hg hl hT hm hu hc hreg (clipped_meas hf n) (clipped_support hs n)
    hτ (h₀ n) ha (clipped_mem hf n) (clipped_bounded F n) ht'
  exact increase_second hl (energy_nonneg hl.le) hε hh hb

def CoerciveAt (d : ℕ) (ε : ℝ) : Prop :=
  ∀ {V Ω : Type} [Countable V] [MeasurableSpace Ω] (T : SimpleGraph V)
    (N : V → Fin d → V) (o : V) (σ : Measure (V → Bool)) [IsProbabilityMeasure σ]
    (ρ : Measure Ω) [IsProbabilityMeasure ρ] (τ : (T ≃g T) → Ω → Ω) (l : ℝ),
    T.IsTree → TreePorts T N → (∀ v, (T.neighborSet v).ncard = d) →
    0 < l → l ≤ 1.05 → TreeGibbs T σ l → TreeMarkovLaw T d σ l →
    Environment ρ τ → Adjacency ρ τ N o →
    ∀ F : V → World Ω V → ℝ, Supported N F → (∀ v, Measurable (F v)) →
    Equivariant ρ σ τ F → (∀ v, MemLp (F v) 2 (ρ.prod σ)) →
    Summable (charge T N ρ σ l F o) →
      let E := energy ρ σ l F o
      let H := second T N ρ σ l F o
      (1+l-ε)*E + (1-ε)*H - (2*Real.sqrt l+ε)*Real.sqrt (E*H) ≤ quadratic T N ρ σ l F o ∧
        (E+H)/4 ≤ (1+l-ε)*E + (1-ε)*H - (2*Real.sqrt l+ε)*Real.sqrt (E*H)

def Theorem132 := ∀ ε : ℝ, 0 < ε → ε ≤ 1/100 → ∀ᶠ d in atTop, CoerciveAt d ε

theorem theorem132_proved : Theorem132 := by
  intro ε hε hε'
  filter_upwards [coefficients ε hε] with d hc
  intro V Ω _ _ T N o σ _ ρ _ τ l hT hN hreg hl hu hg hm hτ ha F hs hf he hi ht
  exact ⟨coercive hN hg hl hT hm hu hc hε.le hreg hf hs hτ he ha hi ht,
    edge_quarter hl.le hu (energy_nonneg hl.le) second_nonneg hε'⟩
end Env
end
end Transition.Table
#print axioms Transition.Table.Env.theorem132_proved
