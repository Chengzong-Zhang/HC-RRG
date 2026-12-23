import Transition.BranchHeapVariance
import Transition.BranchHeapEstimate
namespace Transition.BranchHeap
open Classical MeasureTheory BranchCube BranchFiltration Finset Function Real
open scoped ENNReal
noncomputable section
set_option maxHeartbeats 1000000
set_option linter.unusedSectionVars false

variable {Ω : Type} [m : MeasurableSpace Ω] {b : ℕ} {l q : ℝ}
  {spin : Ω → ℕ → Bool} {T : ℕ → Ω → Ω} {M : Labels Ω} {μ : Measure Ω}
  [IsFiniteMeasure μ] {S : Set Ω} {f : Ω → ℝ}


theorem packet_sum (b n : ℕ) (g : ℕ → ℝ) :
    (∑ k ∈ range n, ∑ i : Fin b, g (b*k+i.val)) = ∑ v ∈ range (b*n), g v := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ,ih,Nat.mul_succ,sum_range_add]
    exact congrArg (_+·) (Fin.sum_univ_eq_sum_range (fun i => g (b*n+i)) b)

theorem sum_absorb (b : ℕ) (w d : ℕ → ℝ)
    (hw : Summable w) (hd : Summable d) (hw₀ : ∀ k, 0 ≤ w k) (hd₀ : ∀ k, 0 ≤ d k)
    (hc : ∀ k, w k ≤ ∑ i : Fin b, (2*d (b*k+i.val)+w (b*k+i.val+1)/2)) :
    (∑' j, w j) ≤ 4*∑' j, d j := by
  have h : (∑' j, w j) ≤ 2*(∑' j, d j)+(∑' j, w j)/2 := by
    apply hw.tsum_le_of_sum_range_le
    intro n
    refine (sum_le_sum (s:=range n) (fun k _ => hc k)).trans ?_
    rw [packet_sum b n (fun v => 2*d v+w (v+1)/2),sum_add_distrib,← mul_sum,← sum_div]
    refine add_le_add (mul_le_mul_of_nonneg_left (hd.sum_le_tsum _ (fun j _ => hd₀ j)) (by norm_num))
      (div_le_div_of_nonneg_right ?_ (by norm_num))
    have ht := hw.sum_le_tsum (range (b*n+1)) (fun j _ => hw₀ j)
    rw [sum_range_succ'] at ht
    linarith only [ht,hw₀ 0]
  linarith

theorem D_nonneg (v : ℕ) : 0 ≤ D μ spin T f v :=
  integral_nonneg fun _ => sq_nonneg _

theorem Law.V_estimate (H : Law b l q μ M spin T) (hS : MeasurableSet[M.sets] S)
    (hf : Measurable f) (hf₂ : MemLp f 2 μ)
    (hb : 128*exp 32 ≤ (b:ℝ)) (hl : 0 ≤ l) (hu : l ≤ 2)
    (hq : 0 < q) (hq' : q < 1) (he : l*(1-q)^(b+1) = q)
    (hD : Summable (D (μ.restrict S) spin T f)) (n : ℕ) :
    V b (μ.restrict S) spin f n - V b (μ.restrict S) spin f 0 ≤
      4*∑' j, D (μ.restrict S) spin T f j := by
  have h := H.on_label hS
  refine (h.V_le H.read (hf₂.restrict S) hq.le hq'.le n).trans
    (sum_absorb b _ _ (h.W_summable H.read (hf₂.restrict S) hq.le hq'.le) hD
      (W_pos hq.le hq'.le) D_nonneg ?_)
  intro k
  rw [W_as_sum]
  exact sum_le_sum fun i _ => h.estimate H.read k i (H.toggle _) hf (hf₂.restrict S)
    hb hl hu hq hq' he (ae_restrict_of_ae (H.untouched _)) (H.restrict_death hS _)

end
end Transition.BranchHeap
#print axioms Transition.BranchHeap.Law.V_estimate
