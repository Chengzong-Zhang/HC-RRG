import Transition.SmallActivityBridgeEnvSymmetry
import Transition.TableSpinErgodic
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

def label (N : V → Fin d → V) (F : V → World Ω V → ℝ) (ρ : Measure Ω)
    (σ : Measure (V → Bool)) (v : V) (ω : Ω) :=
  ∫ s, liftMean N F ρ σ v (ω,s) ∂σ

theorem label_measurable (N : V → Fin d → V) (hf : ∀ v, Measurable (F v)) (v : V) :
    Measurable (label N F ρ σ v) :=
  (liftMean_measurable N hf v).stronglyMeasurable.integral_prod_right'.measurable

theorem label_ae (hN : TreePorts T N) (hg : TreeGibbs T σ l) (hl : 0 < l)
    (hT : T.IsTree) (hm : TreeMarkovLaw T d σ l) (hu : l ≤ 1.05) {ε : ℝ}
    (hc : Coefficients d ε) (hf : ∀ v, Measurable (F v)) (v : V) :
    ∀ᵐ x ∂ρ.prod σ, liftMean N F ρ σ v x = label N F ρ σ v x.1 := by
  have ht (i : V) : ∀ᵐ x ∂ρ.prod σ, liftMean N F ρ σ v (tick N i x) = liftMean N F ρ σ v x :=
    ae_of_ae_map (observe_measurable N hf).aemeasurable
      (proj_fixed (law N F ρ σ) Set.univ (mark v) i (Set.mem_univ _))
  have h := liftMean_measurable (ρ:=ρ) (σ:=σ) N hf v
  apply (Measure.ae_prod_iff_ae_ae (measurableSet_eq_fun h
    ((label_measurable N hf v).comp measurable_fst))).mpr
  filter_upwards [ae_all_iff.mpr fun i => Measure.ae_ae_of_ae_prod (ht i)] with ω hω
  exact spinErgodic hN hg hl hT hm hu hc
    (h.comp (measurable_const (a:=ω) |>.prodMk measurable_id)) hω

theorem spectral (hN : TreePorts T N) (hg : TreeGibbs T σ l) (hl : 0 < l)
    (hT : T.IsTree) (hm : TreeMarkovLaw T d σ l) (hu : l ≤ 1.05) {ε : ℝ}
    (hc : Coefficients d ε) (hf : ∀ v, Measurable (F v)) (hτ : Environment ρ τ)
    (he : Equivariant ρ σ τ F) (ha : Adjacency ρ τ N o)
    (hb : ∀ v, MemLp (mark v) 2 (law N F ρ σ)) :
    -(3*Real.sqrt d * ∫ t, (proj (law N F ρ σ) Set.univ (mark o) t)^2 ∂law N F ρ σ) ≤
      ∑ i, ∫ t, proj (law N F ρ σ) Set.univ (mark o) t *
        proj (law N F ρ σ) Set.univ (mark (N o i)) t ∂law N F ρ σ := by
  let m := label N F ρ σ
  let ν := law N F ρ σ
  let P := fun i => proj ν Set.univ (mark i)
  have hm' (i) : Measurable (m i) := label_measurable N hf i
  have hy (i) := label_ae (ρ:=ρ) hN hg hl hT hm hu hc hf i
  have hf' := observe_measurable N hf
  have hfst : (ρ.prod σ).map Prod.fst = ρ := by simp
  have hi (i) : MemLp (m i) 2 ρ := by
    have him : MemLp (m i ∘ Prod.fst) 2 (ρ.prod σ) :=
      MemLp.ae_eq (hy i) ((proj_mem (hb i) Set.univ).comp_of_map hf'.aemeasurable)
    have hh := (memLp_map_measure_iff (hm' i).aestronglyMeasurable measurable_fst.aemeasurable).mpr him
    rwa [hfst] at hh
  have he' (e : T ≃g T) (i) : ∀ᵐ x ∂ρ, m (e i) (τ e x) = m i x := by
    have hm'' := move_preserving hT hm hl hτ e
    have h₁ := ae_of_ae_map hm''.measurable.aemeasurable (by rw [hm''.map_eq]; exact hy (e i) :
      ∀ᵐ x ∂(ρ.prod σ).map (move τ e), liftMean N F ρ σ (e i) x = m (e i) x.1)
    have h₂ := liftMean_move hN hg hl hT hm hτ hf he hb e i
    have h₃ : ∀ᵐ x ∂ρ.prod σ, m (e i) (τ e x.1) = m i x.1 := by
      filter_upwards [h₁,h₂,hy i] with x h₁ h₂ h₃
      exact h₁.symm.trans (h₂.trans h₃)
    exact (Measure.ae_ae_of_ae_prod h₃).mono fun _ hx => hx.exists.choose_spec
  have hp (i j) : (∫ t, P i t * P j t ∂ν) = ∫ ω, m i ω * m j ω ∂ρ := by
    have h₁ : Measurable (fun t => P i t * P j t) := proj_measurable.mul proj_measurable
    have h₂ : Measurable (fun ω => m i ω * m j ω) := (hm' i).mul (hm' j)
    have hh := integral_map (μ:=ρ.prod σ) measurable_fst.aemeasurable h₂.aestronglyMeasurable
    rw [hfst] at hh
    rw [hh,show ν = (ρ.prod σ).map (observe N F) from rfl,
      integral_map hf'.aemeasurable h₁.aestronglyMeasurable]
    exact integral_congr_ae ((hy i).and (hy j) |>.mono fun _ h => congrArg₂ (· * ·) h.1 h.2)
  have hz := ha m hm' hi he'
  simp only [sq] at hz ⊢
  change -(3*Real.sqrt d * ∫ t, P o t * P o t ∂ν) ≤ ∑ i, ∫ t, P o t * P (N o i) t ∂ν
  simp_rw [hp]
  exact hz
end Env
end
end Transition.Table
#print axioms Transition.Table.Env.spectral
