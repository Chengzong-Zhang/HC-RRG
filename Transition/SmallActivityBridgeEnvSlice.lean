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

variable [Countable V] [IsProbabilityMeasure ρ] [IsProbabilityMeasure σ]

def vacancy (N : V → Fin d → V) (o : V) : Set (World Ω V) :=
  Prod.snd ⁻¹' spinFree N o

def conditioned (N : V → Fin d → V) (ρ : Measure Ω) (σ : Measure (V → Bool)) (o : V) :=
  (σ (spinFree N o))⁻¹ • (ρ.prod σ).restrict (vacancy N o)

def occupation (σ : Measure (V → Bool)) (o : V) := σ.real {x | x o = true}

theorem vacancy_measurable (N : V → Fin d → V) (o : V) :
    MeasurableSet (vacancy (Ω:=Ω) N o) := measurable_snd (spinFree_measurable N o)

theorem occupied_eq (hN : TreePorts T N) (hg : TreeGibbs T σ l) (hl : 0 < l) (o : V) :
    occupation σ o = l * σ.real (spinFree N o) := by
  have he := congrArg (fun μ : Measure (V → Bool) => μ Set.univ) (spinDB hN hg hl o)
  dsimp only at he
  rw [Measure.restrict_apply_univ,Measure.smul_apply,Measure.map_apply (spinToggle_measurable _ _)
    MeasurableSet.univ,Set.preimage_univ,Measure.restrict_apply_univ,smul_eq_mul] at he
  rw [occupation,measureReal_def,he,ENNReal.toReal_mul,ENNReal.toReal_ofReal hl.le]
  rfl

theorem vacancy_pos (hN : TreePorts T N) (hg : TreeGibbs T σ l) (hl : 0 < l)
    (hm : TreeMarkovLaw T d σ l) (o : V) : 0 < σ.real (spinFree N o) := by
  obtain ⟨p,hp,_,_,h⟩ := hm
  have he : occupation σ o = p := (h o).1
  rw [occupied_eq hN hg hl] at he
  exact pos_of_mul_pos_right (hp.trans_eq he.symm) hl.le

theorem conditioned_probability (hN : TreePorts T N) (hg : TreeGibbs T σ l) (hl : 0 < l)
    (hm : TreeMarkovLaw T d σ l) (o : V) :
    IsProbabilityMeasure (conditioned N ρ σ o) := by
  have hp := (ENNReal.toReal_pos_iff.mp (vacancy_pos hN hg hl hm o)).1
  constructor
  rw [conditioned,Measure.smul_apply,Measure.restrict_apply_univ,vacancy,← Set.univ_prod,
    Measure.prod_prod,measure_univ,one_mul,smul_eq_mul,ENNReal.inv_mul_cancel hp.ne' (measure_ne_top _ _)]

theorem condition_eq (hN : TreePorts T N) (hg : TreeGibbs T σ l) (hl : 0 < l)
    (hm : TreeMarkovLaw T d σ l) {G : World Ω V → ℝ}
    (hs : ∀ x ∉ vacancy N o, G x = 0) :
    occupation σ o * (∫ x, G x ∂conditioned N ρ σ o) = l * ∫ x, G x ∂ρ.prod σ := by
  have hp := vacancy_pos hN hg hl hm o
  rw [occupied_eq hN hg hl,conditioned,integral_smul_measure,ENNReal.toReal_inv,
    ← measureReal_def,smul_eq_mul,← integral_indicator (vacancy_measurable N o),
    show (vacancy N o).indicator G = G by
      funext x
      by_cases h : x ∈ vacancy N o
      · exact Set.indicator_of_mem h _
      rw [Set.indicator_of_not_mem h,hs x h]]
  field_simp <;> ring

theorem conditioned_energy (hN : TreePorts T N) (hg : TreeGibbs T σ l) (hl : 0 < l)
    (hm : TreeMarkovLaw T d σ l) (hs : Supported N F) :
    occupation σ o * (∫ x, (F o x)^2 ∂conditioned N ρ σ o) = energy ρ σ l F o :=
  condition_eq hN hg hl hm fun x h => by rw [hs o x h];norm_num

theorem conditioned_bonds (hN : TreePorts T N) (hg : TreeGibbs T σ l) (hl : 0 < l)
    (hm : TreeMarkovLaw T d σ l) (hs : Supported N F) :
    occupation σ o * l * (∑ i, ∫ x, F o x * F (N o i) x ∂conditioned N ρ σ o) =
      l^2 * bonds N ρ σ F o := by
  rw [bonds,mul_comm (occupation σ o),mul_assoc,sq,mul_assoc]
  apply congrArg (fun t : ℝ => l*t)
  rw [mul_sum,mul_sum]
  refine sum_congr rfl fun i _ => condition_eq (ρ:=ρ) (o:=o) (G:=fun x => F o x * F (N o i) x) hN hg hl hm ?_
  intro x h
  exact mul_eq_zero_of_left (hs o x h) _

def insertion (T : SimpleGraph V) (N : V → Fin d → V)
    (F : V → World Ω V → ℝ) (v z : V) (x : World Ω V) :=
  if v ≠ z ∧ ¬ T.Adj v z ∧ x.2 ∈ spinFree N z
  then (F v (tick N z x) - F v x)^2 else 0

theorem conditioned_charge (hN : TreePorts T N) (hg : TreeGibbs T σ l) (hl : 0 < l)
    (hm : TreeMarkovLaw T d σ l) (z : V) :
    occupation σ o * (l * ∫ x, insertion T N F o z x ∂conditioned N ρ σ o) =
      charge T N ρ σ l F o z := by
  have he : birth T N l F o z = fun x =>
      l^2 * (vacancy N o).indicator (insertion T N F o z) x := by
    funext x
    by_cases h : x.2 ∈ spinFree N o
    · rw [Set.indicator_of_mem (show x ∈ vacancy N o from h)]
      simp [birth,insertion,h,mul_ite]
    rw [Set.indicator_of_not_mem (show x ∉ vacancy N o from h)]
    simp [birth,h]
  have hp := vacancy_pos hN hg hl hm o
  rw [charge,he,integral_const_mul,integral_indicator (vacancy_measurable _ _),
    occupied_eq hN hg hl,conditioned,integral_smul_measure,ENNReal.toReal_inv,← measureReal_def,
    smul_eq_mul]
  field_simp <;> ring
end Env
end
end Transition.Table
#print axioms Transition.Table.Env.conditioned_charge
