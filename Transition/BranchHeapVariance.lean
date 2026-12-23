import Transition.BranchHeapAverage
import Mathlib.MeasureTheory.Function.L2Space
namespace Transition.BranchHeap
open Classical MeasureTheory BranchCube BranchFiltration Finset Function Real
open scoped ENNReal
noncomputable section
set_option maxHeartbeats 1000000
set_option linter.unusedSectionVars false

variable {Ω : Type} [m : MeasurableSpace Ω] {b : ℕ} {l q : ℝ}
  {spin : Ω → ℕ → Bool} {T : ℕ → Ω → Ω} {M : Labels Ω} {μ : Measure Ω}
  [IsFiniteMeasure μ] {S : Set Ω} {f : Ω → ℝ}


def V (b : ℕ) (μ : Measure Ω) (spin : Ω → ℕ → Bool) (f : Ω → ℝ) (k : ℕ) :=
  ∑ h, weight b μ spin k h * historyMean μ (past b spin k) f h ^ 2

theorem V_nonneg (k : ℕ) : 0 ≤ V b μ spin f k :=
  sum_nonneg fun h _ => mul_nonneg measureReal_nonneg (sq_nonneg _)

theorem V_eq (hs : Measurable spin) (b : ℕ) (k : ℕ) :
    V b μ spin f k = (∫ x, historyMean μ (past b spin k) f (past b spin k x)^2 ∂μ) :=
  (integral_finite_observation _ (past_meas hs b k) (fun h => historyMean μ (past b spin k) f h^2)).symm

theorem V_bound (hs : Measurable spin) (hf : MemLp f 2 μ) (b : ℕ) (k : ℕ) :
    V b μ spin f k ≤ (∫ x, (f x)^2 ∂μ) := by
  have h₀ := hf.integrable (by norm_num)
  have h₂ := hf.integrable_sq
  have hp := past_meas hs b k
  have he := partition_integral _ hp _ h₂ univ
  simp only [coe_univ,Set.preimage_univ,Measure.restrict_univ] at he
  rw [he]
  refine sum_le_sum fun h _ => ?_
  let s := historyAtom (past b spin k) h
  let u := historyMean μ (past b spin k) f h
  have hu : μ.real s*u = ∫ x in s, f x ∂μ := atom_mul_historyMean _ _ _
  have h₁ : 0 ≤ ∫ x in s, (f x)^2 - 2*u*f x + u^2 ∂μ :=
    integral_nonneg fun x => by simp only [Pi.zero_apply]; linarith only [sq_nonneg (f x-u)]
  have ha : Integrable (fun x => (f x)^2 - 2*u*f x) (μ.restrict s) :=
    h₂.restrict.sub (h₀.restrict.const_mul (2*u))
  rw [integral_add ha (integrable_const _),
    integral_sub h₂.restrict (h₀.restrict.const_mul _),integral_const_mul,← hu,integral_const,
    measureReal_def _ Set.univ,Measure.restrict_apply_univ,smul_eq_mul] at h₁
  change μ.real s * u^2 ≤ ∫ x in s, (f x)^2 ∂μ
  simp only [measureReal_def] at h₁ ⊢
  linarith only [h₁]

theorem PacketLaw.V_prev (H : PacketLaw b q μ spin) (hs : Measurable spin)
    (hf : Integrable f μ) (k : ℕ) :
    V b μ spin f k =
      ∑ h, weight b μ spin k h * (BranchCube.expect b (rate q h) (meanAt b μ spin f k h))^2 := by
  refine sum_congr rfl fun h _ => ?_
  have he := history_tower _ (past_meas hs b k) _ (packet_meas hs b k) f hf h
  by_cases hz : weight b μ spin k h = 0
  · simp [hz]
  have he' : weight b μ spin k h * historyMean μ (past b spin k) f h =
      weight b μ spin k h * BranchCube.expect b (rate q h) (meanAt b μ spin f k h) := by
    refine he.trans ?_
    rw [BranchCube.expect,mul_sum]
    exact sum_congr rfl fun y _ => (congrArg (· * meanAt b μ spin f k h y)
      (H k h y)).trans (mul_assoc _ _ _)
  rw [mul_left_cancel₀ hz he']

theorem PacketLaw.V_next (H : PacketLaw b q μ spin) (hs : Measurable spin)
    (f : Ω → ℝ) (k : ℕ) :
    V b μ spin f (k+1) =
      ∑ h, weight b μ spin k h * sqNorm b (rate q h) (meanAt b μ spin f k h) := by
  rw [V_eq hs]
  refine Eq.trans ?_ (H.integrate hs k (fun h y => (meanAt b μ spin f k h y)^2))
  apply integral_congr_ae
  apply Filter.Eventually.of_forall
  intro x
  have he : historyAtom (past b spin (k+1)) (past b spin (k+1) x) =
      historyAtom (fun ω => (past b spin k ω, packet b spin k ω))
        (past b spin k x, packet b spin k x) := by
    ext z
    simp only [historyAtom,Set.mem_preimage,Set.mem_singleton_iff,Prod.mk.injEq,funext_iff,past]
    constructor
    · intro h
      exact ⟨fun j => h j.castSucc, h (Fin.last k)⟩
    · intro h j
      exact Fin.lastCases h.2 h.1 j
  simp only [meanAt,historyMean,he]

theorem PacketLaw.variation (H : PacketLaw b q μ spin) (hs : Measurable spin)
    (hf : Integrable f μ) (hq : 0 ≤ q) (hu : q ≤ 1) (k : ℕ) :
    V b μ spin f (k+1)-V b μ spin f k ≤ W b q μ spin f k ∧
      W b q μ spin f k ≤ b*(V b μ spin f (k+1)-V b μ spin f k) := by
  rw [H.V_prev hs hf k,H.V_next hs f k,← sum_sub_distrib,mul_sum]
  constructor
  · refine sum_le_sum fun h _ => ?_
    rw [← mul_sub]
    exact mul_le_mul_of_nonneg_left (efron_stein (rate_bounds h hq hu).1
      (rate_bounds h hq hu).2 _) measureReal_nonneg
  · refine sum_le_sum fun h _ => ?_
    rw [← mul_sub,mul_left_comm (b:ℝ)]
    exact mul_le_mul_of_nonneg_left (energy_upper (rate_bounds h hq hu).1
      (rate_bounds h hq hu).2 _) measureReal_nonneg

theorem PacketLaw.W_summable (H : PacketLaw b q μ spin) (hs : Measurable spin)
    (hf : MemLp f 2 μ) (hq : 0 ≤ q) (hu : q ≤ 1) :
    Summable (W b q μ spin f) := by
  apply summable_of_sum_range_le (W_pos hq hu) (c:=(b:ℝ)*∫ x, (f x)^2 ∂μ)
  intro n
  refine le_trans (sum_le_sum (s:=range n) (fun k _ =>
    (H.variation hs (hf.integrable (by norm_num)) hq hu k).2)) ?_
  rw [← mul_sum,sum_range_sub]
  exact mul_le_mul_of_nonneg_left ((sub_le_self _ (V_nonneg _)).trans (V_bound hs hf b n))
    (Nat.cast_nonneg b)

theorem PacketLaw.V_le (H : PacketLaw b q μ spin) (hs : Measurable spin)
    (hf : MemLp f 2 μ) (hq : 0 ≤ q) (hu : q ≤ 1) (n : ℕ) :
    V b μ spin f n - V b μ spin f 0 ≤ ∑' j, W b q μ spin f j := by
  have h := sum_le_sum (s:=range n) (fun k _ =>
    (H.variation hs (hf.integrable (by norm_num)) hq hu k).1)
  rw [sum_range_sub] at h
  exact h.trans ((H.W_summable hs hf hq hu).sum_le_tsum _ (fun j _ => W_pos hq hu j))

end
end Transition.BranchHeap
#print axioms Transition.BranchHeap.PacketLaw.variation
