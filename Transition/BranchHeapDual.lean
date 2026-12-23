import Transition.BranchHeapAverage
namespace Transition.BranchHeap
open Classical MeasureTheory BranchCube BranchFiltration Finset Function Real
open scoped ENNReal
noncomputable section
set_option maxHeartbeats 1000000
set_option linter.unusedSectionVars false

variable {Ω : Type} [m : MeasurableSpace Ω] {b : ℕ} {l q : ℝ}
  {spin : Ω → ℕ → Bool} {T : ℕ → Ω → Ω} {M : Labels Ω} {μ : Measure Ω}
  [IsFiniteMeasure μ] {S : Set Ω} {f : Ω → ℝ}


theorem finite_pairing {K : Type} [Fintype K] [MeasurableSpace K] [MeasurableSingletonClass K]
    (obs : Ω → K) (ho : Measurable obs) (hf : Integrable f μ) (g : K → ℝ) :
    (∫ x, g (obs x)*f x ∂μ) = ∑ i, μ.real (historyAtom obs i) * (g i*historyMean μ obs f i) := by
  have he : (fun x => g (obs x)*f x) = fun x =>
      ∑ i : K, g i * (historyAtom obs i).indicator f x := by
    funext x
    simp only [historyAtom,Set.indicator_apply,Set.mem_preimage,Set.mem_singleton_iff,mul_ite,mul_zero]
    rw [sum_ite_eq]
    simp
  rw [he,integral_finset_sum univ (f:=fun i x => g i * (historyAtom obs i).indicator f x)
    (fun i _ => (hf.indicator (show MeasurableSet (historyAtom obs i) from
      ho (measurableSet_singleton i))).const_mul _)]
  refine sum_congr rfl fun i _ => ?_
  rw [integral_const_mul,integral_indicator (show MeasurableSet (historyAtom obs i) from
    ho (measurableSet_singleton i)),mul_left_comm,measureReal_def,atom_mul_historyMean]

theorem PacketLaw.pairing (H : PacketLaw b q μ spin) (hs : Measurable spin)
    (hf : Integrable f μ) (k : ℕ) (g : History b k → Cube b → ℝ) :
    (∫ x, g (past b spin k x) (packet b spin k x)*f x ∂μ) =
      ∑ h, weight b μ spin k h * BranchCube.expect b (rate q h)
        (fun y => g h y * meanAt b μ spin f k h y) := by
  have ht := finite_pairing _ ((past_meas hs b k).prodMk (packet_meas hs b k))
    hf (fun t => g t.1 t.2)
  rw [Fintype.sum_prod_type] at ht
  rw [ht]
  simp only [BranchCube.expect,mul_sum]
  exact sum_congr rfl fun h _ => sum_congr rfl fun y _ =>
    (congrArg (· * (g h y * meanAt b μ spin f k h y)) (H k h y)).trans (mul_assoc _ _ _)

def gradAt (b : ℕ) (μ : Measure Ω) (spin : Ω → ℕ → Bool) (f : Ω → ℝ) (k : ℕ)
    (i : Fin b) (h : History b k) (y : Cube b) :=
  if free h then slope (meanAt b μ spin f k h) i y else 0

def grad (b : ℕ) (μ : Measure Ω) (spin : Ω → ℕ → Bool) (f : Ω → ℝ) (k : ℕ)
    (i : Fin b) (x : Ω) :=
  gradAt b μ spin f k i (past b spin k x) (packet b spin k x)

theorem PacketLaw.grad_id (H : PacketLaw b q μ spin) (hs : Measurable spin)
    (hf : Integrable f μ) (k : ℕ) (i : Fin b) :
    (∫ x, coeff q (spin x (b*k+i.val))*grad b μ spin f k i x*f x ∂μ) = C b q μ spin f k i := by
  refine (H.pairing hs hf k (fun h y => coeff q (y i)*gradAt b μ spin f k i h y)).trans ?_
  refine sum_congr rfl fun h _ => congrArg (_ * ·) ?_
  by_cases hh : free h
  · simpa only [gradAt,rate,if_pos hh] using bit_id q (meanAt b μ spin f k h) i
  simp [gradAt,rate,hh,cost,BranchCube.expect]

theorem PacketLaw.grad_sq1 (H : PacketLaw b q μ spin) (hs : Measurable spin)
    (f : Ω → ℝ) (k : ℕ) (i : Fin b) :
    (∫ x, (if spin x (b*k+i.val) then ((1-q)*grad b μ spin f k i x)^2 else 0) ∂μ) =
      (1-q)*C b q μ spin f k i := by
  refine (H.integrate hs k (fun h y => if y i then ((1-q)*gradAt b μ spin f k i h y)^2 else 0)).trans ?_
  rw [C,mul_sum]
  refine sum_congr rfl fun h _ => ?_
  rw [mul_left_comm (1-q)]
  by_cases hh : free h
  · simp only [gradAt,rate,if_pos hh,bit_cost1]
  simp [gradAt,rate,hh,cost,BranchCube.expect]

theorem PacketLaw.grad_sq0 (H : PacketLaw b q μ spin) (hs : Measurable spin)
    (f : Ω → ℝ) (k : ℕ) (i : Fin b) :
    q * (∫ x, (if spin x (b*k+i.val) then 0 else (grad b μ spin f k i x)^2) ∂μ) =
      C b q μ spin f k i := by
  have h := H.integrate hs k (fun h y => if y i then 0 else (gradAt b μ spin f k i h y)^2)
  refine (congrArg (q * ·) h).trans ?_
  rw [mul_sum]
  refine sum_congr rfl fun h _ => ?_
  rw [mul_left_comm q]
  by_cases hh : free h
  · simp only [gradAt,rate,if_pos hh,bit_cost0]
  simp [gradAt,rate,hh,cost,BranchCube.expect]

end
end Transition.BranchHeap
#print axioms Transition.BranchHeap.PacketLaw.grad_id
