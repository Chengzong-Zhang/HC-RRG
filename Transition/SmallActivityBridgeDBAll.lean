import Transition.SmallActivityBridgeAway
import Transition.SmallActivityBridgeBalance
namespace Transition.Table
noncomputable section
open Classical P8Hardcore Finset Filter
open scoped Topology
set_option maxHeartbeats 1000000
variable {V : Type} {B : ℝ}
variable {T : SimpleGraph V}
section Finite
open Spread Local Band Empirical MeasureTheory
variable {m d : ℕ} {G : Graph m} {W : Type} [Fintype W] {N : V → Fin d → V}
  {p : W → ℝ} {π : W → V → Fin m} {o : V} {w : ℝ} {g : Field G} {R : State G → ℝ}
variable {j : V}
theorem db_draw_away (hπ : ∀ a, Covers N G (π a)) (hw : 0 < w) (hw' : w ≤ 1.05)
    (hp : IsProbability p) (hR : normSq (hardCore G (fun _ => w)) R = 1)
    (hu : Uniform p π o) (hd : DegreeLE G d) (hN : TreePorts T N)
    (q : T.Walk o j) (g : Field G) (f : Record V → ℝ) (hf : ∀ x, |f x| ≤ 1) :
    (mean (weights G w R p) (fun s => occupied j f (draw G g R π s)) -
      w * mean (weights G w R p) (fun s => birthTest N j f (draw G g R π s))) ^ 2 ≤
      (((d+1)^q.length:ℕ):ℝ)^2 * (4.1 * (birthEnergy G (fun _ => w) R / m)) := by
  let F (a : W) (X : State G) := f (record G g R (π a) X)
  refine le_trans (le_of_eq (congrArg (fun x : ℝ => x^2) ?_))
    (db_away hw hw' hp hR hu hd hN hπ q F (fun _ _ => hf _))
  simp only [mean,Fintype.sum_prod_type,weights,tilted,dbErr,Spread.upper,mul_sub,mul_sum,← sum_sub_distrib]
  rw [sum_comm]
  refine sum_congr rfl fun a _ => sum_congr rfl fun X _ => ?_
  simp only [draw,occupied,birthTest,legal_record G (hπ a),shift_record,F]
  by_cases hi : π a j ∈ X.val
  · have h : ¬Available G X (π a j) := fun h => h.1 hi
    simp only [record,run,List.foldl_nil,decide_eq_true hi,if_neg h,if_true,if_pos hi,if_false,dif_neg h]
    ring
  by_cases h : Available G X (π a j)
  · simp only [toggle_insert G h,record,run,List.foldl_nil,decide_eq_false hi,
      Bool.false_eq_true,if_false,if_neg hi,if_pos h,dif_pos h]
    ring
  simp only [record,run,List.foldl_nil,decide_eq_false hi,
    Bool.false_eq_true,if_false,if_neg hi,if_neg h,dif_neg h]
  ring
end Finite
open Spread Local Band Empirical MeasureTheory
variable {d : ℕ} {n : ℕ → ℕ} {G : ∀ i, Graph (n i)} {v : ℕ → ℝ}
  {g : ∀ i, Field (G i)} {R : ∀ i, State (G i) → ℝ}
  {W : ℕ → Type} [∀ i, Fintype (W i)] {p : ∀ i, W i → ℝ} {π : ∀ i, W i → V → Fin (n i)}
  {N : V → Fin d → V} {o : V} {φ : ℕ → ℕ} {ν : Measure (Record V)} {l : ℝ}
theorem DrawLimit.db_all (h : DrawLimit G v g R p π φ ν)
    (hφ : Tendsto φ atTop atTop) (hl : Tendsto (v ∘ φ) atTop (𝓝 l))
    (hπ : ∀ i a, Covers N (G i) (π i a)) (hu : ∀ i, Uniform (p i) (π i) o)
    (hd : ∀ i, DegreeLE (G i) d) (hN : TreePorts T N) (ht : T.Connected)
    (hp : ∀ i, IsProbability (p i)) (hv : ∀ i, 0 < v i ∧ v i ≤ 1.05)
    (hR : ∀ i, normSq (hardCore (G i) (fun _ => v i)) (R i) = 1)
    (he : Tendsto (fun i => birthEnergy (G i) (fun _ => v i) (R i)/(n i:ℝ)) atTop (𝓝 0)) :
    ∀ j, ContinuousDB N j ν l := by
  intro j f hf hb
  let q := (ht o j).some
  have h₁ := h _ (continuous_occupied j hf)
  have h₂ := hl.mul (h _ (continuous_birthTest N j hf))
  have h₃ := ((he.comp hφ).const_mul (4.1:ℝ)).const_mul ((((d+1)^q.length:ℕ):ℝ)^2)
  rw [mul_zero,mul_zero] at h₃
  suffices (∫ x, occupied j f x ∂ν) - l * (∫ x, birthTest N j f x ∂ν) = 0 from
    sub_eq_zero.mp this
  apply sq_eq_zero_iff.mp
  refine le_antisymm (le_of_tendsto_of_tendsto ((h₁.sub h₂).pow 2) h₃ ?_) (sq_nonneg _)
  exact Eventually.of_forall fun i => db_draw_away (hπ _) (hv _).1 (hv _).2 (hp _) (hR _)
    (hu _) (hd _) hN q (g _) f hb
end
end Transition.Table
#print axioms Transition.Table.DrawLimit.db_all