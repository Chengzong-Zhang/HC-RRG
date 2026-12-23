import Transition.BranchHeapRMS
namespace Transition.BranchHeap
open Classical MeasureTheory BranchCube BranchFiltration Finset Function Real
open scoped ENNReal
noncomputable section
set_option maxHeartbeats 1000000
set_option linter.unusedSectionVars false

variable {Ω : Type} [m : MeasurableSpace Ω] {b : ℕ} {l q : ℝ}
  {spin : Ω → ℕ → Bool} {T : ℕ → Ω → Ω} {M : Labels Ω} {μ : Measure Ω}
  [IsFiniteMeasure μ] {S : Set Ω} {f : Ω → ℝ}


variable {g : Ω → ℝ}
def slice (spin : Ω → ℕ → Bool) (v : ℕ) (c : Bool) := {x | spin x v = c}

theorem slice_meas (hs : Measurable spin) (v : ℕ) (c : Bool) :
    MeasurableSet (slice spin v c) :=
  ((measurable_pi_apply v).comp hs) (measurableSet_singleton c)

theorem atom_meas (hs : Measurable spin) (b : ℕ) (y : Cube b) :
    MeasurableSet (atom b spin y) :=
  packet_meas hs b 0 (measurableSet_singleton y)

theorem atom_bit {y : Cube b} {x : Ω} (hx : x ∈ atom b spin y) (i : Fin b) :
    spin x i.val = y i := by
  have he : roots b spin x = y := hx
  simpa only [roots,packet,mul_zero,zero_add] using congrFun he i

theorem Law.root_mass (H : Law b l q μ M spin T) (S : Set Ω)
    (hS : MeasurableSet[M.sets] S) (y : Cube b) :
    μ.real (S ∩ atom b spin y) = μ.real S * mass b q y := by
  let h : History b 0 := fun i => Fin.elim0 i
  have ha : {x | past b spin 0 x = h} = Set.univ :=
    Set.eq_univ_iff_forall.mpr fun _ => Subsingleton.elim _ _
  have ht := H.markov S hS 0 h y
  rw [ha,Set.inter_univ,if_pos (show free h from fun i => Fin.elim0 i)] at ht
  exact ht

theorem Law.atom_mass (H : Law b l q μ M spin T) (y : Cube b) :
    μ.real (atom b spin y) = μ.real Set.univ * mass b q y := by
  simpa only [Set.univ_inter] using H.root_mass _ (@MeasurableSet.univ Ω M.sets) y

theorem Law.rms_slice (H : Law b l q μ M spin T)
    (i : Fin b) (c : Bool) (hf : MemLp f 2 (μ.restrict (slice spin i.val c)))
    (hg : MemLp g 2 (μ.restrict (slice spin i.val c))) :
    μ.real Set.univ * BranchCube.expect b q (fun y => if y i = c then
      (rms b μ spin f y-rms b μ spin g y)^2 else 0) ≤
      moment (μ.restrict (slice spin i.val c)) (f-g) := by
  let s := slice spin i.val c
  have hh := partition_integral _ (packet_meas H.read b 0) _ (hf.sub hg).integrable_sq univ
  rw [coe_univ,Set.preimage_univ,Measure.restrict_univ] at hh
  unfold moment
  rw [hh,BranchCube.expect,mul_sum]
  refine sum_le_sum fun y _ => ?_
  rw [← mul_assoc,← H.atom_mass]
  by_cases h : y i = c
  · have hs : atom b spin y ⊆ s := fun x hx => (atom_bit hx i).trans h
    rw [if_pos h]
    change _ ≤ moment ((μ.restrict s).restrict (atom b spin y)) (f-g)
    rw [Measure.restrict_restrict_of_subset hs]
    refine le_trans (le_of_eq ?_) (rms_diff (hf.mono_measure (Measure.restrict_mono hs le_rfl))
      (hg.mono_measure (Measure.restrict_mono hs le_rfl)))
    rw [← rms_mul,← rms_mul,← mul_sub,mul_pow,Real.sq_sqrt measureReal_nonneg]
  rw [if_neg h,mul_zero]
  exact integral_nonneg fun x => sq_nonneg _

theorem Law.rms_norm (H : Law b l q μ M spin T) (hf : MemLp f 2 μ) :
    μ.real Set.univ * sqNorm b q (rms b μ spin f) = moment μ f := by
  have hh := partition_integral _ (packet_meas H.read b 0) _ hf.integrable_sq univ
  rw [coe_univ,Set.preimage_univ,Measure.restrict_univ] at hh
  unfold moment sqNorm BranchCube.expect
  rw [hh,mul_sum]
  refine sum_congr rfl fun y _ => ?_
  rw [← mul_assoc,← H.atom_mass]
  exact rms_square b μ spin f y

theorem Law.rms_vacant (H : Law b l q μ M spin T) (f : Ω → ℝ) :
    μ.real Set.univ * ((1-q)^b * (rms b μ spin f (fun _ => false))^2) =
      moment (μ.restrict (atom b spin (fun _ => false))) f := by
  rw [← rms_square,H.atom_mass,mul_assoc]
  simp [mass]

end
end Transition.BranchHeap
#print axioms Transition.BranchHeap.Law.rms_slice
