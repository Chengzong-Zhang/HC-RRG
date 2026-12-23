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

def cut (n : ℕ) (x : ℝ) := min (max x (-(n:ℝ))) (n:ℝ)

def clipped (F : V → World Ω V → ℝ) (n : ℕ) (v : V) (x : World Ω V) := cut n (F v x)

theorem cut_zero (n : ℕ) : cut n 0 = 0 := by
  rw [cut,max_eq_left (by simp),min_eq_left (by positivity)]

theorem cut_lip (n : ℕ) (x y : ℝ) : |cut n x - cut n y| ≤ |x-y| := by
  refine (abs_min_sub_min_le_max _ _ _ _).trans (max_le ?_ (by simp))
  exact (abs_max_sub_max_le_max _ _ _ _).trans (max_le le_rfl (by simp))

theorem cut_abs (n : ℕ) (x : ℝ) : |cut n x| ≤ |x| := by simpa [cut_zero] using cut_lip n x 0

theorem cut_limit (x : ℝ) : Tendsto (fun n => cut n x) atTop (𝓝 x) := by
  apply tendsto_const_nhds.congr'
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop |x|)] with n hn
  rw [cut,max_eq_left (abs_le.mp hn).1,min_eq_left (abs_le.mp hn).2]

theorem clipped_bounded (F : V → World Ω V → ℝ) (n : ℕ) (v : V) (x : World Ω V) :
    |clipped F n v x| ≤ (n:ℝ) :=
  abs_le.mpr ⟨le_min (le_max_right _ _) (by linarith [Nat.cast_nonneg (α:=ℝ) n]),min_le_right _ _⟩

theorem clipped_meas (hf : ∀ v, Measurable (F v)) (n : ℕ) (v : V) : Measurable (clipped F n v) :=
  ((hf v).max measurable_const).min measurable_const

theorem clipped_mem (hf : ∀ v, Measurable (F v)) (n : ℕ) (v : V) :
    MemLp (clipped F n v) 2 (ρ.prod σ) := by
  apply MemLp.of_bound (clipped_meas hf n v).aestronglyMeasurable (n:ℝ)
  exact Eventually.of_forall fun x => by rw [Real.norm_eq_abs];exact clipped_bounded _ _ _ _

theorem clipped_support (hs : Supported N F) (n : ℕ) : Supported N (clipped F n) := by
  intro v x h
  rw [clipped,hs v x h,cut_zero]

theorem clipped_pair (hf : ∀ v, Measurable (F v)) (hi : ∀ v, MemLp (F v) 2 (ρ.prod σ)) (v w : V) :
    Tendsto (fun n => ∫ x, clipped F n v x * clipped F n w x ∂ρ.prod σ) atTop
      (𝓝 (∫ x, F v x * F w x ∂ρ.prod σ)) := by
  refine tendsto_integral_of_dominated_convergence (fun x => ‖F v x * F w x‖)
    (fun n => ((clipped_meas hf n v).mul (clipped_meas hf n w)).aestronglyMeasurable)
    ((hi v).integrable_mul (hi w)).norm ?_ ?_
  · intro n
    filter_upwards with x
    rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_mul,abs_mul]
    exact mul_le_mul (cut_abs _ _) (cut_abs _ _) (abs_nonneg _) (abs_nonneg _)
  exact Eventually.of_forall fun x => (cut_limit (F v x)).mul (cut_limit (F w x))

theorem clipped_energy (hf : ∀ v, Measurable (F v)) (hi : ∀ v, MemLp (F v) 2 (ρ.prod σ)) :
    Tendsto (fun n => energy ρ σ l (clipped F n) v) atTop (𝓝 (energy ρ σ l F v)) := by
  simpa only [energy,sq] using (clipped_pair hf hi v v).const_mul l

theorem clipped_bonds (hf : ∀ v, Measurable (F v)) (hi : ∀ v, MemLp (F v) 2 (ρ.prod σ)) :
    Tendsto (fun n => bonds N ρ σ (clipped F n) v) atTop (𝓝 (bonds N ρ σ F v)) :=
  tendsto_finset_sum univ fun i _ => clipped_pair hf hi v (N v i)

theorem clipped_birth (n : ℕ) (x : World Ω V) :
    birth T N l (clipped F n) v z x ≤ birth T N l F v z x := by
  unfold birth
  split
  · apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
    rw [← sq_abs,← sq_abs (F v (tick N z x) - F v x)]
    exact pow_le_pow_left₀ (abs_nonneg _) (cut_lip _ _ _) _
  exact le_rfl

theorem clipped_charge (hN : TreePorts T N) (hg : TreeGibbs T σ l) (hl : 0 < l)
    (hf : ∀ v, Measurable (F v)) (hs : Supported N F) (hi : ∀ v, MemLp (F v) 2 (ρ.prod σ))
    (n : ℕ) (v z : V) :
    charge T N ρ σ l (clipped F n) v z ≤ charge T N ρ σ l F v z :=
  integral_mono (birth_integrable hN hg hl (clipped_meas hf n) (clipped_support hs n)
    (clipped_mem hf n) v z) (birth_integrable hN hg hl hf hs hi v z) (clipped_birth n)

theorem clipped_second (hN : TreePorts T N) (hg : TreeGibbs T σ l) (hl : 0 < l)
    (hf : ∀ v, Measurable (F v)) (hs : Supported N F) (hi : ∀ v, MemLp (F v) 2 (ρ.prod σ))
    (ht : Summable (charge T N ρ σ l F o)) (n : ℕ) :
    Summable (charge T N ρ σ l (clipped F n) o) ∧
      second T N ρ σ l (clipped F n) o ≤ second T N ρ σ l F o := by
  have h₁ := clipped_charge hN hg hl hf hs hi n o
  have h₂ := Summable.of_nonneg_of_le (fun _ => charge_nonneg) h₁ ht
  exact ⟨h₂,h₂.tsum_le_tsum h₁ ht⟩
end Env
end
end Transition.Table
#print axioms Transition.Table.Env.clipped_second
