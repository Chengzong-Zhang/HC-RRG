import Transition.SmallActivityBridgeFixed
namespace Transition.Table
noncomputable section
open Classical P8Hardcore Finset Filter
open scoped Topology
set_option maxHeartbeats 1000000
variable {V : Type} {B : ℝ}
open Spread Local Band Empirical MeasureTheory
variable {m d : ℕ} {G : Graph m} {W : Type} [Fintype W] {N : V → Fin d → V}
  {p : W → ℝ} {π : W → V → Fin m} {o : V} {w : ℝ} {g : Field G} {R : State G → ℝ}

theorem Uniform.fiber (hu : Uniform p π o) (hm : 0 < m) (j : Fin m) :
    (univ.filter fun a => π a o = j).Nonempty := by
  by_contra h
  have h' : ∀ a, π a o ≠ j := fun a ha => h ⟨a,mem_filter.mpr ⟨mem_univ a,ha⟩⟩
  have hh := hu (fun i => if i = j then 1 else 0)
  simp [mean,h'] at hh
  exact hm.ne' (by exact_mod_cast hh.symm)

def spins (x : Record V) := fun j => x.1 j []

theorem spins_continuous : Continuous (spins (V:=V)) := by unfold spins;fun_prop

theorem average_swap (G : Graph m) (w : ℝ) (R : State G → ℝ) (p : W → ℝ)
    (f : State G × W → ℝ) :
    mean (weights G w R p) f =
      mean p (fun a => mean (tilted G (fun _ => w) R) (fun X => f (X,a))) := by
  simp only [mean,Fintype.sum_prod_type,weights,mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun a _ => sum_congr rfl fun X _ => by ring

theorem average_choice (G : Graph m) (w : ℝ) (R : State G → ℝ)
    (hu : Uniform p π o) (q : Fin m → W) (F : W → State G → ℝ) :
    mean p (fun a => mean (tilted G (fun _ => w) R) (F (q (π a o)))) =
      mean (tilted G (fun _ => w) R) (fun X => (∑ j, F (q j) X) / m) := by
  rw [hu (fun j => mean (tilted G (fun _ => w) R) (F (q j)))]
  simp only [mean,← mul_div_assoc,mul_sum,← sum_div]
  rw [sum_comm]

theorem avg_sandwich (hm : 0 < m) (hu : Uniform p π o) (hp : IsProbability p)
    (g : Field G) (w : ℝ) (R : State G → ℝ) (f : (V → Bool) → ℝ) :
    ∃ q r : Fin m → W, (∀ j, π (q j) o = j) ∧ (∀ j, π (r j) o = j) ∧
      mean (tilted G (fun _ => w) R) (fixedAvg (fun j => π (q j)) f) ≤
        mean (weights G w R p) (fun s => f (spins (draw G g R π s))) ∧
      mean (weights G w R p) (fun s => f (spins (draw G g R π s))) ≤
        mean (tilted G (fun _ => w) R) (fixedAvg (fun j => π (r j)) f) := by
  let F (a : W) (X : State G) := f (spins (draw G g R π (X,a)))
  let H (a) := mean (tilted G (fun _ => w) R) (F a)
  choose q hq hq' using fun j => exists_min_image _ H (hu.fiber hm j)
  choose r hr hr' using fun j => exists_max_image _ H (hu.fiber hm j)
  have hh (a : W) : a ∈ univ.filter fun b => π b o = π a o := mem_filter.mpr ⟨mem_univ _,rfl⟩
  rw [average_swap]
  refine ⟨q,r,fun j => (mem_filter.mp (hq j)).2,fun j => (mem_filter.mp (hr j)).2,?_,?_⟩
  · refine le_trans (average_choice G w R hu q F).ge ?_
    exact sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (hq' _ _ (hh a)) (hp.1 a)
  refine le_trans ?_ (average_choice G w R hu r F).le
  exact sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (hr' _ _ (hh a)) (hp.1 a)
end
end Transition.Table
#print axioms Transition.Table.avg_sandwich