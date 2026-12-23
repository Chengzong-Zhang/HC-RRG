import Transition.SmallActivityBridgeSampling
import Transition.SmallActivityTiltedDB
namespace Transition.Table
noncomputable section
open Classical P8Hardcore Finset Filter
open scoped Topology
set_option maxHeartbeats 1000000
variable {V : Type} {B : ℝ}
open Spread Local Band Empirical MeasureTheory
variable {m d : ℕ} {G : Graph m} {W : Type} [Fintype W] {N : V → Fin d → V}
  {p : W → ℝ} {π : W → V → Fin m} {o : V} {w : ℝ} {g : Field G} {R : State G → ℝ}

theorem db_average (hw : 0 < w) (hw' : w ≤ 1.05) (hp : IsProbability p)
    (hR : normSq (hardCore G (fun _ => w)) R = 1) (hu : Uniform p π o)
    (F : W → State G → ℝ) (hF : ∀ a X, |F a X| ≤ 1) :
    mean p (fun a => dbErr G (fun _ => w) R (π a o) (F a)) ^ 2 ≤
      4.1 * (birthEnergy G (fun _ => w) R / m) := by
  let e (i : Fin m) (a : W) := dbErr G (fun _ => w) R i (F a)
  have hs : (univ : Finset W).Nonempty := by
    by_contra h
    have hh := hp.2
    rw [not_nonempty_iff_eq_empty.mp h,sum_empty] at hh
    exact zero_ne_one hh
  have hd (b : Fin m → W) :
      mean p (fun a => e (π a o) (b (π a o))) ^ 2 ≤
        4.1 * (birthEnergy G (fun _ => w) R / m) := by
    rw [hu (fun i => e i (b i))]
    exact tilted_db G (fun _ => w) R (fun _ => hw) (fun _ => hw') (fun i => F (b i))
      (fun i => hF (b i)) hR
  let D := mean p (fun a => e (π a o) a)
  rcases le_total 0 D with h|h
  · choose b _ hb using fun i => exists_max_image univ (e i) hs
    have hh : D ≤ mean p (fun a => e (π a o) (b (π a o))) :=
      sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (hb _ _ (mem_univ a)) (hp.1 a)
    exact (pow_le_pow_left₀ h hh 2).trans (hd b)
  choose b _ hb using fun i => exists_min_image univ (e i) hs
  have hh : mean p (fun a => e (π a o) (b (π a o))) ≤ D :=
    sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (hb _ _ (mem_univ a)) (hp.1 a)
  have h' := pow_le_pow_left₀ (neg_nonneg.mpr h) (neg_le_neg hh) 2
  rw [neg_sq,neg_sq] at h'
  exact h'.trans (hd b)

def occupied (o : V) (f : Record V → ℝ) (x : Record V) :=
  if x.1 o [] then f x else 0

def birthTest (N : V → Fin d → V) (o : V) (f : Record V → ℝ) (x : Record V) :=
  if legal N o x then f (shift o x) else 0

theorem db_draw (hπ : ∀ a, Covers N G (π a)) (hw : 0 < w) (hw' : w ≤ 1.05)
    (hp : IsProbability p) (hR : normSq (hardCore G (fun _ => w)) R = 1)
    (hu : Uniform p π o) (g : Field G) (f : Record V → ℝ) (hf : ∀ x, |f x| ≤ 1) :
    (mean (weights G w R p) (fun s => occupied o f (draw G g R π s)) -
      w * mean (weights G w R p) (fun s => birthTest N o f (draw G g R π s))) ^ 2 ≤
      4.1 * (birthEnergy G (fun _ => w) R / m) := by
  let F (a : W) (X : State G) := f (record G g R (π a) X)
  refine le_trans (le_of_eq (congrArg (fun x : ℝ => x^2) ?_))
    (db_average hw hw' hp hR hu F (fun _ _ => hf _))
  simp only [mean,Fintype.sum_prod_type,weights,tilted,dbErr,Spread.upper,mul_sub,mul_sum,← sum_sub_distrib]
  rw [sum_comm]
  refine sum_congr rfl fun a _ => sum_congr rfl fun X _ => ?_
  simp only [draw,occupied,birthTest,legal_record G (hπ a),shift_record,F]
  by_cases hi : π a o ∈ X.val
  · have h : ¬Available G X (π a o) := fun h => h.1 hi
    simp only [record,run,List.foldl_nil,decide_eq_true hi,if_neg h,if_true,if_pos hi,if_false,dif_neg h]
    ring
  by_cases h : Available G X (π a o)
  · simp only [toggle_insert G h,record,run,List.foldl_nil,decide_eq_false hi,
      Bool.false_eq_true,if_false,if_neg hi,if_pos h,dif_pos h]
    ring
  simp only [record,run,List.foldl_nil,decide_eq_false hi,
    Bool.false_eq_true,if_false,if_neg hi,if_neg h,dif_neg h]
  ring
end
end Transition.Table
#print axioms Transition.Table.db_draw