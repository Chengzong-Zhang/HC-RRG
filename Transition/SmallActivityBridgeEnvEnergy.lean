import Transition.SmallActivityBridgeEnvLaw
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

def energy (ρ : Measure Ω) (σ : Measure (V → Bool)) (l : ℝ) (F : V → World Ω V → ℝ) (v : V) :=
  l * ∫ x, (F v x)^2 ∂ρ.prod σ

def bonds (N : V → Fin d → V) (ρ : Measure Ω) (σ : Measure (V → Bool))
    (F : V → World Ω V → ℝ) (v : V) :=
  ∑ i, ∫ x, F v x * F (N v i) x ∂ρ.prod σ

def birth (T : SimpleGraph V) (N : V → Fin d → V) (l : ℝ)
    (F : V → World Ω V → ℝ) (v z : V) (x : World Ω V) :=
  if v ≠ z ∧ ¬ T.Adj v z ∧ x.2 ∈ spinFree N v ∧ x.2 ∈ spinFree N z
  then l^2 * (F v (tick N z x) - F v x)^2 else 0

def charge (T : SimpleGraph V) (N : V → Fin d → V) (ρ : Measure Ω) (σ : Measure (V → Bool))
    (l : ℝ) (F : V → World Ω V → ℝ) (v z : V) := ∫ x, birth T N l F v z x ∂ρ.prod σ

def second (T : SimpleGraph V) (N : V → Fin d → V) (ρ : Measure Ω) (σ : Measure (V → Bool))
    (l : ℝ) (F : V → World Ω V → ℝ) (v : V) := ∑' z, charge T N ρ σ l F v z

def quadratic (T : SimpleGraph V) (N : V → Fin d → V) (ρ : Measure Ω) (σ : Measure (V → Bool))
    (l : ℝ) (F : V → World Ω V → ℝ) (v : V) :=
  (1+l)*energy ρ σ l F v + l^2 * bonds N ρ σ F v + second T N ρ σ l F v

theorem birth_nonneg (x : World Ω V) : 0 ≤ birth T N l F v z x := by
  unfold birth
  split <;> positivity

theorem charge_nonneg : 0 ≤ charge T N ρ σ l F v z :=
  integral_nonneg birth_nonneg

theorem second_nonneg : 0 ≤ second T N ρ σ l F v :=
  tsum_nonneg fun _ => charge_nonneg

theorem energy_eq (hf : ∀ v, Measurable (F v)) :
    tableEnergy (law N F ρ σ) v l = energy ρ σ l F v := by
  have hm : Measurable (Table.square v) := (mark_measurable v).pow_const 2
  rw [tableEnergy,law,integral_map (observe_measurable N hf).aemeasurable hm.aestronglyMeasurable]
  rfl

theorem bonds_eq (hf : ∀ v, Measurable (F v)) (hi : ∀ v, MemLp (F v) 2 (ρ.prod σ)) :
    (∫ t, adjacent N v t ∂law N F ρ σ) = bonds N ρ σ F v := by
  have hm : Measurable (adjacent N v) :=
    Finset.measurable_sum _ fun i _ => (mark_measurable _).mul (mark_measurable _)
  rw [law,integral_map (observe_measurable N hf).aemeasurable hm.aestronglyMeasurable]
  exact integral_finset_sum _ fun i _ => (hi v).integrable_mul (hi (N v i))

theorem remote_measurable (T : SimpleGraph V) (N : V → Fin d → V) (l : ℝ) (v z : V) :
    Measurable (remoteCost T N v l z) := by
  unfold remoteCost
  by_cases he : v ≠ z ∧ ¬ T.Adj v z
  · simp only [if_pos he]
    exact (measurable_const.mul (free_continuous N _).measurable).mul
      ((free_continuous N _).measurable.mul (by fun_prop))
  simp only [if_neg he];exact measurable_const

theorem birth_eq (x : World Ω V) :
    remoteCost T N v l z (observe N F x) = birth T N l F v z x := by
  have he (i) : legal N i (observe N F x) ↔ x.2 ∈ spinFree N i := Iff.rfl
  by_cases h : v ≠ z ∧ ¬ T.Adj v z
  · by_cases hv : x.2 ∈ spinFree N v <;> by_cases hz : x.2 ∈ spinFree N z <;>
      simp [remoteCost,h,birth,h.1,h.2,changeCost,freeIndicator,he,hv,hz]
    exact Or.inl rfl
  rw [remoteCost,if_neg h,birth,if_neg (fun h' => h ⟨h'.1,h'.2.1⟩)]

theorem charge_eq (hf : ∀ v, Measurable (F v)) :
    toll T N (law N F ρ σ) l v z = charge T N ρ σ l F v z := by
  rw [toll,law,integral_map (observe_measurable N hf).aemeasurable
    (remote_measurable _ _ _ _ _).aestronglyMeasurable]
  simp only [charge,birth_eq]

theorem birth_measurable (hf : ∀ v, Measurable (F v)) : Measurable (birth T N l F v z) := by
  have h := (remote_measurable T N l v z).comp (observe_measurable N hf)
  simpa only [Function.comp_def,birth_eq] using h

theorem mark_square (hf : ∀ v, Measurable (F v)) (hi : ∀ v, MemLp (F v) 2 (ρ.prod σ)) (v : V) :
    MemLp (mark v) 2 (law N F ρ σ) :=
  (memLp_map_measure_iff (mark_measurable v).aestronglyMeasurable
    (observe_measurable N hf).aemeasurable).mpr (hi v)

theorem birth_integrable (hN : TreePorts T N) (hg : TreeGibbs T σ l) (hl : 0 < l)
    (hf : ∀ v, Measurable (F v)) (hs : Supported N F) (hi : ∀ v, MemLp (F v) 2 (ρ.prod σ))
    (v z : V) : Integrable (birth T N l F v z) (ρ.prod σ) := by
  have hr := law_rev (ρ:=ρ) hN hg hl hf hs
  have ht := (hr.db z).integrable_shift hl hr.consistent ((mark_measurable v).pow_const 2)
    (mark_square hf hi v (N:=N)).integrable_sq
  have hm : Measurable (fun t => mark v (shift z t)^2) :=
    ((mark_measurable v).comp (shift_continuous z).measurable).pow_const _
  have h₁ : MemLp (F v ∘ tick N z) 2 (ρ.prod σ) := by
    apply (memLp_two_iff_integrable_sq ((hf v).comp (tick_measurable _ _)).aestronglyMeasurable).mpr
    exact (integrable_map_measure hm.aestronglyMeasurable (observe_measurable N hf).aemeasurable).mp ht
  apply (((h₁.sub (hi v)).integrable_sq).const_mul (l^2)).mono'
    (birth_measurable hf).aestronglyMeasurable
  filter_upwards with x
  rw [Real.norm_of_nonneg (birth_nonneg _)]
  unfold birth
  split
  · exact le_rfl
  exact mul_nonneg (sq_nonneg _) (sq_nonneg _)
end Env
end
end Transition.Table
#print axioms Transition.Table.Env.birth_integrable
