import Transition.BranchHeap
import Transition.BranchHistoryTower
import Transition.BranchCubeBound
namespace Transition.BranchHeap
open Classical MeasureTheory BranchCube BranchFiltration Finset Function Real
open scoped ENNReal
noncomputable section
set_option maxHeartbeats 1000000
set_option linter.unusedSectionVars false

variable {Ω : Type} [m : MeasurableSpace Ω] {b : ℕ} {l q : ℝ}
  {spin : Ω → ℕ → Bool} {T : ℕ → Ω → Ω} {M : Labels Ω} {μ : Measure Ω}
  [IsFiniteMeasure μ] {S : Set Ω} {f : Ω → ℝ}


def meanAt (b : ℕ) (μ : Measure Ω) (spin : Ω → ℕ → Bool) (f : Ω → ℝ) (k : ℕ)
    (h : History b k) (y : Cube b) :=
  historyMean μ (fun x => (past b spin k x,packet b spin k x)) f (h,y)

def rate {k : ℕ} (q : ℝ) (h : History b k) := if free h then q else 0

def weight (b : ℕ) (μ : Measure Ω) (spin : Ω → ℕ → Bool) (k : ℕ) (h : History b k) :=
  μ.real (historyAtom (past b spin k) h)

def W (b : ℕ) (q : ℝ) (μ : Measure Ω) (spin : Ω → ℕ → Bool) (f : Ω → ℝ) (k : ℕ) :=
  ∑ h, weight b μ spin k h * energy b (rate q h) (meanAt b μ spin f k h)

def C (b : ℕ) (q : ℝ) (μ : Measure Ω) (spin : Ω → ℕ → Bool) (f : Ω → ℝ) (k : ℕ)
    (i : Fin b) :=
  ∑ h, weight b μ spin k h *
    BranchCube.expect b (rate q h) (cost (rate q h) (meanAt b μ spin f k h) i)

theorem W_as_sum (b : ℕ) (q : ℝ) (μ : Measure Ω) (spin : Ω → ℕ → Bool) (f : Ω → ℝ) (k : ℕ) :
    W b q μ spin f k = ∑ i, C b q μ spin f k i := by
  unfold W C energy
  simp_rw [mul_sum]
  exact sum_comm

theorem rate_bounds {k : ℕ} (h : History b k) (hq : 0 ≤ q) (hu : q ≤ 1) :
    0 ≤ rate q h ∧ rate q h ≤ 1 := by
  unfold rate
  split <;> constructor <;> linarith

theorem W_pos (hq : 0 ≤ q) (hu : q ≤ 1) (k : ℕ) : 0 ≤ W b q μ spin f k :=
  sum_nonneg fun h _ => mul_nonneg measureReal_nonneg
    (energy_nonneg (rate_bounds h hq hu).1 (rate_bounds h hq hu).2 _)

theorem packet_meas (hs : Measurable spin) (b k : ℕ) :
    Measurable (packet b spin k) :=
  measurable_pi_lambda _ fun _ => (measurable_pi_apply _).comp hs

theorem past_meas (hs : Measurable spin) (b k : ℕ) :
    Measurable (past b spin k) :=
  measurable_pi_lambda _ fun _ => packet_meas hs _ _

def PacketLaw (b : ℕ) (q : ℝ) (μ : Measure Ω) (spin : Ω → ℕ → Bool) :=
  ∀ k, ∀ h : History b k, ∀ y : Cube b,
    μ.real (historyAtom (fun x => (past b spin k x,packet b spin k x)) (h,y)) =
      weight b μ spin k h * mass b (rate q h) y

theorem Law.on_label (H : Law b l q μ M spin T) (hS : MeasurableSet[M.sets] S) :
    PacketLaw b q (μ.restrict S) spin := by
  intro k h y
  rw [history_pair_atom,weight,measureReal_def,measureReal_def,
    Measure.restrict_apply (show MeasurableSet (historyAtom (past b spin k) h ∩
      historyAtom (packet b spin k) y) from ((past_meas H.read b k)
        (measurableSet_singleton h)).inter ((packet_meas H.read b k) (measurableSet_singleton y))),
    Measure.restrict_apply (show MeasurableSet (historyAtom (past b spin k) h)
      from (past_meas H.read b k) (measurableSet_singleton h)),
    Set.inter_comm _ S,Set.inter_comm _ S,← Set.inter_assoc]
  exact H.markov S hS k h y

theorem PacketLaw.integrate (H : PacketLaw b q μ spin) (hs : Measurable spin)
    (k : ℕ) (g : History b k → Cube b → ℝ) :
    (∫ x, g (past b spin k x) (packet b spin k x) ∂μ) =
      ∑ h, weight b μ spin k h * BranchCube.expect b (rate q h) (g h) := by
  have ht := integral_finite_observation (μ:=μ) _
    ((past_meas hs b k).prodMk (packet_meas hs b k)) (fun t => g t.1 t.2)
  rw [Fintype.sum_prod_type] at ht
  rw [ht]
  simp only [BranchCube.expect,mul_sum]
  exact sum_congr rfl fun h _ => sum_congr rfl fun y _ =>
    (congrArg (· * g h y) (H k h y)).trans (mul_assoc _ _ _)

end
end Transition.BranchHeap
#print axioms Transition.BranchHeap.PacketLaw.integrate
