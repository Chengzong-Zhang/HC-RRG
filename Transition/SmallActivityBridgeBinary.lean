import Mathlib.Analysis.NormedSpace.FunctionSeries
import Mathlib.Analysis.SpecificLimits.Normed
import Transition.SmallActivityBridgeWeak
namespace Transition.Table
noncomputable section
open Classical P8Hardcore Finset Filter
open scoped Topology
set_option maxHeartbeats 1000000
variable {V : Type} {B : ℝ}

def digit (B : ℝ) (b : Bool) := if b then B else -B

def remainder (B x : ℝ) : ℕ → ℝ
  | 0 => x
  | k+1 => 2 * remainder B x k - digit B (decide (0 ≤ remainder B x k))

def code (B x : ℝ) (i : ℕ) := decide (0 ≤ remainder B x i)
def term (B : ℝ) (i : ℕ) (s : ℕ → Bool) := digit B (s i) * (1/2:ℝ)^i / 2
def value (B : ℝ) (s : ℕ → Bool) := ∑' i, term B i s

theorem term_norm (i : ℕ) (s : ℕ → Bool) :
    ‖term B i s‖ = |B|/2 * (1/2:ℝ)^i := by
  rw [term,Real.norm_eq_abs,abs_div,abs_mul,abs_of_pos (by norm_num : 0 < (2:ℝ)),
    abs_of_pos (by positivity : 0 < (1/2:ℝ)^i)]
  have hu : |digit B (s i)| = |B| := by cases h : s i <;> simp [digit]
  rw [hu]
  ring

theorem summable_norm (B : ℝ) :
    Summable (fun i : ℕ => |B|/2 * (1/2:ℝ)^i) :=
  (summable_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)).mul_left _

theorem value_continuous (B : ℝ) : Continuous (value B) := by
  refine continuous_tsum (f:=term B) ?_ (summable_norm B) (fun i s => (term_norm i s).le)
  intro i
  exact (((continuous_of_discreteTopology (f:=digit B)).comp (continuous_apply i)).mul
    continuous_const).div_const _

theorem remainder_bound {x : ℝ} (hx : |x| ≤ B) (i : ℕ) : |remainder B x i| ≤ B := by
  induction i with
  | zero => exact hx
  | succ i ih =>
    obtain ⟨h₁,h₂⟩ := abs_le.mp ih
    rw [remainder,abs_le]
    by_cases h : 0 ≤ remainder B x i
    · simp only [digit,decide_eq_true h,if_true];constructor <;> linarith
    simp only [digit,decide_eq_false h,Bool.false_eq_true,if_false]
    constructor <;> linarith

theorem value_code {x : ℝ} (hx : |x| ≤ B) : value B (code B x) = x := by
  have hsum (n : ℕ) : (∑ i ∈ range n, term B i (code B x)) =
      x - remainder B x n * (1/2:ℝ)^n := by
    induction n with
    | zero => simp [remainder]
    | succ n ih =>
      rw [sum_range_succ,ih,remainder,pow_succ]
      unfold term code
      ring
  have ht : Tendsto (fun i => remainder B x i * (1/2:ℝ)^i) atTop (𝓝 0) := by
    have h := (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2)
      (by norm_num)).const_mul B
    rw [mul_zero] at h
    refine squeeze_zero_norm (fun i => ?_) h
    rw [Real.norm_eq_abs,abs_mul,abs_of_pos (by positivity : 0 < (1/2:ℝ)^i)]
    exact mul_le_mul_of_nonneg_right (remainder_bound hx i) (by positivity)
  refine HasSum.tsum_eq ((hasSum_iff_tendsto_nat_of_summable_norm ?_).mpr ?_)
  · simp only [term_norm]
    exact summable_norm B
  simpa only [hsum,sub_zero] using ht.const_sub x
end
end Transition.Table
#print axioms Transition.Table.value_code
#print axioms Transition.Table.value_continuous