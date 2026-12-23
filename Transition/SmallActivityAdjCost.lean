import Transition.SmallActivityCore
import Transition.SmallActivityFieldH
namespace Transition.Amp
open P8Hardcore Finset Real
noncomputable section
open Classical
set_option maxHeartbeats 800000
open Local
variable {n : ℕ} (G : Graph n) (u : Fin n → ℝ) (g : Field G) (W : ℝ)

theorem adj_mass {d : ℕ} (hd : DegreeLE G d) (f : Fin n → ℝ) (hf : ∀ i, 0 ≤ f i) :
    (∑ i, ∑ j, if G.Adj i j then f i + f j else 0) ≤ 2 * (d:ℝ) * ∑ i, f i := by
  have hh : (∑ i, ∑ _j ∈ Part.N G univ i, f i) ≤ (d:ℝ)*∑ i, f i := by
    rw [mul_sum]
    refine sum_le_sum fun i _ => ?_
    rw [sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Part.deg_bound G univ hd i)) (hf i)
  have ht := Part.transpose G univ f
  unfold Part.N at hh ht
  simp only [← sum_filter,sum_add_distrib]
  linarith

theorem mean_idx (f : State G → ℝ) : mean (hardCore G u) f =
    @mean _ (Small.stateFintype G) (hardCore G u) f :=
  congrArg (fun S => @mean _ S (hardCore G u) f) (Small.stateFintype_eq G)

theorem state_sum (q : State G → Fin n → Fin n → ℝ) :
    fieldSum G u q = mean (hardCore G u) (fun X => ∑ i, ∑ j, q X i j) := by
  rw [mean_idx]
  simp only [mean,fieldSum,mul_sum]
  symm
  rw [sum_comm]
  exact sum_congr rfl fun i _ => sum_comm

def mass (X : State G) (i : Fin n) := u i * (g i X)^2
def Q (X : State G) := ∑ i, mass G u g X i

theorem state_E : E G u g = mean (hardCore G u) (Q G u g) := by
  rw [mean_idx]
  simp only [E,Q,mass,mean,mul_sum]
  rw [sum_comm]

theorem state_H :
    H G u g = mean (hardCore G u) (fun X => ∑ i, ∑ j, diffTerm G u g i j X) :=
  state_sum G u (fun X i j => diffTerm G u g i j X)

theorem adj_cost {d : ℕ} (hd : DegreeLE G d) (hu : ∀ i, 0 < u i) :
    fieldSum G u (fun X i j =>
      if G.Adj i j then mass G u g X i + mass G u g X j else 0) ≤
      2 * (d:ℝ) * E G u g := by
  rw [state_sum,state_E,mean,mean,mul_sum]
  refine sum_le_sum fun X _ => ?_
  rw [mul_left_comm (2*(d:ℝ))]
  exact mul_le_mul_of_nonneg_left (adj_mass G hd _ (fun i => mul_nonneg (hu i).le
    (sq_nonneg _))) (hardCore_pos G u hu X).le
end
end Transition.Amp
#print axioms Transition.Amp.adj_cost
