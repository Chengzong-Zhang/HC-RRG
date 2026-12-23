import Transition.SmallActivityBridgeOperator
import Transition.SmallActivityBridgeBlend
namespace Transition.Table
noncomputable section
open Classical P8Hardcore Finset Filter
open scoped Topology
set_option maxHeartbeats 1000000
variable {V : Type} {B : ℝ}
open Spread Local Band Empirical MeasureTheory
open scoped InnerProductSpace
variable {d : ℕ} {N : V → Fin d → V} {o : V} {T : SimpleGraph V}
  {ν : Measure (Record V)} {C : ℝ} {y : ℕ → ℝ} {l : ℝ}
namespace Reversible
variable [Countable V] (h : Reversible N ν l)

def round : ℕ → V → Vector ν →L[ℝ] Vector ν
  | 0, i => h.operator i
  | k+1, i => ((d:ℝ)+1)⁻¹ • (h.operator i + ∑ j, round k (N i j))

theorem round_succ (k : ℕ) (i : V) (x : Vector ν) :
    h.round (k+1) i x = blend (h.operator i x) (fun j => h.round k (N i j) x) := by
  rw [round,ContinuousLinearMap.smul_apply,ContinuousLinearMap.add_apply,
    ContinuousLinearMap.sum_apply]
  rfl

theorem round_le (k : ℕ) (i : V) (x : Vector ν) : ‖h.round k i x‖ ≤ ‖x‖ := by
  induction k generalizing i with
  | zero => exact h.operator_le i x
  | succ k ih =>
    rw [h.round_succ]
    exact blend_le (h.operator_le _ _) (fun _ => ih _)

theorem round_fixed (k : ℕ) (i : V) (x : Vector ν) :
    h.round (k+1) i x = x ↔ h.operator i x = x ∧ ∀ j, h.round k (N i j) x = x := by
  rw [h.round_succ]
  exact blend_fixed (h.operator_le _ _) (fun _ => h.round_le _ _ _)

theorem decreasing (i : V) (x : Vector ν) {r s : ℕ} (hle : r ≤ s)
    (hs : h.round s i x = x) : h.round r i x = x := by
  induction r generalizing i s with
  | zero =>
    cases s with
    | zero => exact hs
    | succ s => exact ((h.round_fixed s i x).mp hs).1
  | succ r ih =>
    cases s with
    | zero => omega
    | succ s =>
      rw [h.round_fixed] at hs ⊢
      exact ⟨hs.1,fun j => ih _ (Nat.le_of_succ_le_succ hle) (hs.2 j)⟩

theorem fixed_iff (i : V) (x : Vector ν) : h.operator i x = x ↔
    (∀ᵐ t ∂ν, x (shift i t) = x t) := by
  constructor
  · intro he
    have ha := h.operator_spec i x
    rw [he] at ha
    filter_upwards [ha,h.consistent] with t ht hc
    by_cases h₁ : t ∈ occupiedSet i
    · have hz : 0 < chance N i l t := by
        rw [chance,(flag_eq i t).mpr h₁,freeIndicator]
        have hl := h.positive
        split <;> positivity
      rw [site,eq_comm,add_eq_left,mul_eq_zero] at ht
      exact sub_eq_zero.mp (ht.resolve_left hz.ne')
    by_cases h₂ : t ∈ freeSet N i
    · have hz : 0 < chance N i l t := by
        rw [chance,(free_eq N i t).mpr h₂,flag]
        have hl := h.positive
        split <;> positivity
      rw [site,eq_comm,add_eq_left,mul_eq_zero] at ht
      exact sub_eq_zero.mp (ht.resolve_left hz.ne')
    rw [hc.blocked h₁ h₂]
  intro he
  apply Lp.ext
  filter_upwards [h.operator_spec i x,he] with t ht he'
  rw [ht,site,he',sub_self,mul_zero,add_zero]

theorem all_fixed (ht : T.Connected) (hN : TreePorts T N) (i : V) (x : Vector ν) :
    (∀ r, h.round r i x = x) ↔ ∀ j, ∀ᵐ t ∂ν, x (shift j t) = x t := by
  constructor
  · intro h₁ j
    apply (h.fixed_iff j x).mp
    have hw (u v : V) (q : T.Walk u v) (hh : h.round q.length u x = x) :
        h.operator v x = x := by
      induction q with
      | nil => exact hh
      | @cons a b c hadj p ih =>
        obtain ⟨k,hk⟩ := hN.complete a b hadj
        apply ih
        have hh' := ((h.round_fixed p.length a x).mp hh).2 k
        rwa [hk] at hh'
    exact hw i j (ht i j).some (h₁ _)
  intro h₁ r
  induction r generalizing i with
  | zero => exact (h.fixed_iff i x).mpr (h₁ i)
  | succ r ih =>
    exact (h.round_fixed _ _ _).mpr ⟨(h.fixed_iff i x).mpr (h₁ i),fun _ => ih _⟩
end Reversible
end
end Transition.Table
#print axioms Transition.Table.Reversible.all_fixed