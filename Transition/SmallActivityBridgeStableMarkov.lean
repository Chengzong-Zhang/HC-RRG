import Transition.SmallActivityBridgePosterior
import Transition.SmallActivityBridgeFiber
namespace Transition.Table
noncomputable section
open Classical P8Hardcore Finset Filter
open scoped Topology
set_option maxHeartbeats 1000000
variable {V : Type} {B : ℝ}
open Spread Local Band Empirical MeasureTheory BranchPosterior SimpleGraph
variable {d : ℕ} {N : V → Fin d → V} {o : V} {T : SimpleGraph V}
  {a : Forward N} {ν : Measure (Record V)} {μ : Measure (V → Bool)} {l p q : ℝ}
variable [Countable V] [IsProbabilityMeasure ν]

theorem stable_variance (hr : Reversible N ν l)
    (hm : Markov T N a (ν.map spins) l p q)
    (v : V) (i : Fin d) {A : Set (Record V)} (ha : Stable ν (Side a v i) A)
    (hv : A ⊆ bit v false) (k : ℕ) :
    (ν.real (A ∩ bit (N v i) true) - ν.real A * q)^2 ≤ generationVariance (d-1) l q k := by
  let r (w) := ν.real (A ∩ fiber a k v i w)
  let W := (generationPosterior (d-1) l q k).2
  let ρ := (generationPosterior (d-1) l q k).1
  have hs := treeShape_of_isAcyclic hm.ports a hm.tree.2
  have h₁ (w) : ν.real ((A ∩ bit (N v i) true) ∩ fiber a k v i w) = r w * W w := by
    rw [Set.inter_right_comm]
    exact posterior_all hr hm k v i w _ ((ha.mono (fun _ hx => ⟨k,hx⟩)).inter
      (fiber_stable hr hs _ _ _ _)) (fun _ hx => hv hx.1) (fun _ hx => hx.2)
  have h₂ : ν.real (A ∩ bit (N v i) true) = ∑ w, r w * W w :=
    (fiber_split (ha.1.inter (bit_measurable _ _)) a k v i).trans (sum_congr rfl fun w _ => h₁ w)
  have h₃ : ν.real A = ∑ w, r w := fiber_split ha.1 a k v i
  have h₄ : (∑ w, r w * W w) - (∑ w, r w)*q = ∑ w, r w * (W w-q) := by
    simp only [sum_mul,mul_sub,sum_sub_distrib]
  have h₅ := sum_sq_le_sum_mul_sum_of_sq_eq_mul univ
    (r:=fun w => r w * (W w-q)) (f:=r) (g:=fun w => r w*(W w-q)^2)
    (fun _ _ => measureReal_nonneg) (fun _ _ => mul_nonneg measureReal_nonneg (sq_nonneg _))
    (fun _ _ => by ring)
  have h₆ : mean ρ W = q := (generation_invariants _ hm.activity.le hm.pos.le hm.lt hm.fix k).2.1
  rw [h₂,h₃,h₄]
  refine h₅.trans ((mul_le_of_le_one_left
    (sum_nonneg fun _ _ => mul_nonneg measureReal_nonneg (sq_nonneg _))
    (h₃.symm.le.trans measureReal_le_one)).trans ?_)
  change _ ≤ variance ρ W
  rw [variance,h₆]
  exact sum_le_sum fun w _ => mul_le_mul_of_nonneg_right (hm.fiber_le k v i hv w) (sq_nonneg _)

def Decay (b : ℕ) (l q : ℝ) :=
  Tendsto (fun k => generationVariance b l q (k+1)) atTop (𝓝 0)

theorem decay_large :
    ∃ B, ∀ b ≥ B, ∀ l q : ℝ, 0 ≤ l → l ≤ 2 → 0 ≤ q → q < 1 →
      l*(1-q)^b*(1-q) = q → Decay b l q := by
  obtain ⟨B,hB⟩ := generation_posterior_decay
  refine ⟨B,fun b hb l q hl hl' hq hq' hf => ?_⟩
  have ht : Tendsto (fun k : ℕ => (1/2:ℝ)^k) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (by simpa only [zero_mul] using ht.mul_const (generationVariance b l q 1))
    (fun k => generationVariance_nonneg b hl hq hq' hf (k+1)) (hB b hb l q hl hl' hq hq' hf)

theorem stable_markov (hr : Reversible N ν l)
    (hm : Markov T N a (ν.map spins) l p q) (hd : Decay (d-1) l q)
    (v : V) (i : Fin d) {A : Set (Record V)} (ha : Stable ν (Side a v i) A)
    (hv : A ⊆ bit v false) (b : Bool) :
    ν.real (A ∩ bit (N v i) b) = ν.real A * (if b then q else 1-q) := by
  have hs := ge_of_tendsto hd (Eventually.of_forall fun k => stable_variance hr hm v i ha hv (k+1))
  have he := sub_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hs (sq_nonneg _)))
  cases b
  · simp only [Bool.false_eq_true,if_false]
    linarith only [ha.split (N v i),he]
  exact he
end
end Transition.Table
#print axioms Transition.Table.stable_markov