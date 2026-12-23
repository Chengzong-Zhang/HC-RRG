import Transition.SmallActivityBridgeDrawDB
import Transition.EmpiricalCoverBall
namespace Transition.Table
noncomputable section
open Classical P8Hardcore Finset Filter
open scoped Topology
set_option maxHeartbeats 1000000
variable {V : Type} {B : ℝ}
open Spread Local Band Empirical MeasureTheory
variable {m d : ℕ} {G : Graph m} {W : Type} [Fintype W] {N : V → Fin d → V}
  {p : W → ℝ} {π : W → V → Fin m} {o : V} {w : ℝ} {g : Field G} {R : State G → ℝ}
open Part
variable {T : SimpleGraph V} {j : V}

theorem Uniform.dominate (hu : Uniform p π o) (hp : IsProbability p) (hd : DegreeLE G d)
    (hN : TreePorts T N) (hπ : ∀ a, Covers N G (π a)) (q : T.Walk o j)
    (f : Fin m → ℝ) (hf : ∀ i, 0 ≤ f i) :
    mean p (fun a => f (π a j)) ≤
      ((d+1)^q.length:ℕ) * ((∑ i, f i) / m) := by
  let r := q.length
  let F (i) := ∑ k ∈ ball G r i, f k
  have hh : mean p (fun a => f (π a j)) ≤ mean p (fun a => F (π a o)) := by
    refine sum_le_sum fun a _ => mul_le_mul_of_nonneg_left ?_ (hp.1 a)
    exact single_le_sum (f:=f) (fun k _ => hf k)
      (mem_filter.mpr ⟨mem_univ _,cover_path_close hN (hπ a) q le_rfl⟩)
  refine hh.trans ?_
  rw [hu F,← mul_div_assoc,mul_sum]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  unfold F ball
  simp only [sum_filter]
  rw [sum_comm]
  refine sum_le_sum fun k _ => ?_
  calc
    _ = ∑ _i ∈ ball G r k, f k := by
      rw [ball,sum_filter]
      exact sum_congr rfl fun i _ => if_congr ⟨Close.symm,Close.symm⟩ rfl rfl
    _ ≤ _ := by
      rw [sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (ball_card G hd k r)) (hf k)

theorem dbErr_neg (i : Fin m) (F : State G → ℝ) :
    dbErr G (fun _ => w) R i (fun X => -F X) = -dbErr G (fun _ => w) R i F := by
  unfold dbErr Spread.upper mean
  rw [show ∀ a b : ℝ, -(a-b) = -a - -b from fun a b => by ring]
  congr 1
  all_goals
    rw [← sum_neg_distrib]
    refine sum_congr rfl fun X _ => ?_
    dsimp only
    split_ifs <;> ring

theorem db_maximal (hp : IsProbability p) (F : W → State G → ℝ) (hF : ∀ a X, |F a X| ≤ 1)
    (i : Fin m) :
    ∃ H : State G → ℝ, (∀ X, |H X| ≤ 1) ∧ 0 ≤ dbErr G (fun _ => w) R i H ∧
      ∀ a, |dbErr G (fun _ => w) R i (F a)| ≤ dbErr G (fun _ => w) R i H := by
  have hs : (univ : Finset W).Nonempty := by
    by_contra h
    have hh := hp.2
    rw [not_nonempty_iff_eq_empty.mp h,sum_empty] at hh
    exact zero_ne_one hh
  obtain ⟨a,_,ha⟩ := exists_max_image univ (fun b => |dbErr G (fun _ => w) R i (F b)|) hs
  rcases le_total 0 (dbErr G (fun _ => w) R i (F a)) with h|h
  · exact ⟨F a,hF a,h,fun b => (ha b (mem_univ _)).trans_eq (abs_of_nonneg h)⟩
  refine ⟨fun X => -F a X,fun X => by rw [abs_neg]; exact hF a X,?_⟩
  rw [dbErr_neg]
  exact ⟨neg_nonneg.mpr h,fun b => (ha b (mem_univ _)).trans_eq (abs_of_nonpos h)⟩

theorem db_away (hw : 0 < w) (hw' : w ≤ 1.05) (hp : IsProbability p)
    (hR : normSq (hardCore G (fun _ => w)) R = 1) (hu : Uniform p π o)
    (hd : DegreeLE G d) (hN : TreePorts T N) (hπ : ∀ a, Covers N G (π a)) (q : T.Walk o j)
    (F : W → State G → ℝ) (hF : ∀ a X, |F a X| ≤ 1) :
    mean p (fun a => dbErr G (fun _ => w) R (π a j) (F a)) ^ 2 ≤
      (((d+1)^q.length:ℕ):ℝ)^2 * (4.1 * (birthEnergy G (fun _ => w) R / m)) := by
  choose H h₁ h₂ h₃ using db_maximal (R:=R) (w:=w) hp F hF
  rw [← sq_abs]
  have hb := hu.dominate hp hd hN hπ q _ h₂
  refine le_trans (pow_le_pow_left₀ (abs_nonneg _) (le_trans ?_ hb) 2) ?_
  · unfold mean
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun a _ => ?_)
    rw [abs_mul,abs_of_nonneg (hp.1 a)]
    exact mul_le_mul_of_nonneg_left (h₃ _ a) (hp.1 a)
  rw [mul_pow]
  exact mul_le_mul_of_nonneg_left
    (tilted_db G (fun _ => w) R (fun _ => hw) (fun _ => hw') H h₁ hR) (sq_nonneg _)
end
end Transition.Table
#print axioms Transition.Table.db_away