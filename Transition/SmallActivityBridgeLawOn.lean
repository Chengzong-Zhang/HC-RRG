import Transition.SmallActivityBridgeOnBranch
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
namespace Heap
variable [Countable V] [IsProbabilityMeasure ν] {ρ : Measure (Record V)}
variable (H : Heap a v i) (hs : TreeShape a) (h : Mixing T N a ν l p q)

include hs h in
theorem past_on (hr : OnBranch a v i ν ρ)
    (k : ℕ) (w : History (d-1) k) (y : BranchCube.Cube (d-1)) :
    ρ.real ({t | H.history k t = w} ∩ {t | H.group k t = y}) =
      ρ.real {t | H.history k t = w} * BranchCube.mass (d-1) (if free w then q else 0) y := by
  obtain ⟨c,A,_,ha,hv,rfl⟩ := hr
  let D := A ∩ {t | H.history k t = w}
  let m := a.next (H.prev k) (H.port k)
  have h₂ (j) : Stable ν (Side a (H.vertex k) (m j)) D := by
    have h' := (ha.mono (H.child_sub hs k j)).inter (H.history_stable hs h.rev k w j)
    rw [sector,H.step,H.next] at h'
    exact h'
  have h₃ : D ⊆ bit (H.vertex k) (if free w then false else true) :=
    fun _ ht => H.vacant_history (hv ht.1) ht.2
  have hh := h.packet_mass (H.vertex k) m (a.inj _ _) h₂ h₃ y
  have he (t : Record V) : (fun j => t.1 (N (H.vertex k) (m j)) []) = H.group k t := by
    funext j
    unfold Heap.group
    rw [H.vertex_child]
  simp_rw [he] at hh
  have hreal (S : Set (Record V)) :
      (c • ν.restrict A).real S = c.toReal * ν.real (A ∩ S) := by
    rw [measureReal_def,Measure.smul_apply,Measure.restrict_apply' ha.1,Set.inter_comm S,
      smul_eq_mul,ENNReal.toReal_mul,measureReal_def]
  rw [hreal,hreal,← Set.inter_assoc,hh,mul_assoc]
  split <;> simp [D]

include h in
theorem law_on (hr : OnBranch a v i ν ρ) :
    Law (d-1) l q ρ (emptyLabels (Record V))
      (listedSpin (H.embedding hs)) (fun n => shift (H.embedding hs n)) := by
  refine ⟨bot_le,?_,fun n => (shift_continuous _).measurable,?_,?_,
    H.death_on hs h.rev hr,?_⟩
  · exact measurable_pi_lambda _ fun n =>
      (measurable_pi_apply (H.embedding hs n)).comp (spins_continuous (V:=V)).measurable
  · intro S hS n
    rcases MeasurableSpace.measurableSet_bot_iff.mp hS with rfl|rfl <;> simp
  · intro n
    refine hr.ae ?_
    filter_upwards [h.rev.consistent] with t ht _ m hm
    exact ht.fixed [] _ _ (fun he => hm ((H.embedding hs).injective he.symm))
  intro S hS k w y
  rcases MeasurableSpace.measurableSet_bot_iff.mp hS with rfl|rfl
  · simp
  simp_rw [Set.univ_inter,H.history_past hs,H.group_packet hs]
  exact H.past_on hs h hr k w y
end Heap
end
end Transition.Table
#print axioms Transition.Table.Heap.law_on