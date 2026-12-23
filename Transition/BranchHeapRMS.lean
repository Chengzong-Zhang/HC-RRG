import Transition.BranchHeapGap
namespace Transition.BranchHeap
open Classical MeasureTheory BranchCube BranchFiltration Finset Function Real
open scoped ENNReal
noncomputable section
set_option maxHeartbeats 1000000
set_option linter.unusedSectionVars false

variable {Ω : Type} [m : MeasurableSpace Ω] {b : ℕ} {l q : ℝ}
  {spin : Ω → ℕ → Bool} {T : ℕ → Ω → Ω} {M : Labels Ω} {μ : Measure Ω}
  [IsFiniteMeasure μ] {S : Set Ω} {f : Ω → ℝ}


variable {g : Ω → ℝ} {δ : ℝ}
def moment (μ : Measure Ω) (f : Ω → ℝ) := ∫ x, (f x)^2 ∂μ

theorem moment_nonneg (μ : Measure Ω) (f : Ω → ℝ) : 0 ≤ moment μ f :=
  integral_nonneg fun x => sq_nonneg _

theorem lp_moment (hf : MemLp f 2 μ) :
    ‖hf.toLp f‖^2 = moment μ f := by
  rw [← real_inner_self_eq_norm_sq,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hf.coeFn_toLp] with x hx
  rw [hx,pow_two]; rfl

theorem rms_diff (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    (√(moment μ f) - √(moment μ g))^2 ≤ moment μ (f-g) := by
  rw [← lp_moment hf,← lp_moment hg,← lp_moment (hf.sub hg),sqrt_sq (norm_nonneg _),
    sqrt_sq (norm_nonneg _),MemLp.toLp_sub]
  exact sq_le_sq.mpr ((abs_norm_sub_norm_le _ _).trans (le_abs_self _))

def roots (b : ℕ) (spin : Ω → ℕ → Bool) := packet b spin 0

def atom (b : ℕ) (spin : Ω → ℕ → Bool) (y : Cube b) := historyAtom (roots b spin) y

def rms (b : ℕ) (μ : Measure Ω) (spin : Ω → ℕ → Bool) (f : Ω → ℝ) (y : Cube b) :=
  √(moment (μ.restrict (atom b spin y)) f / μ.real (atom b spin y))

theorem rms_mul (b : ℕ) (μ : Measure Ω) [IsFiniteMeasure μ] (spin : Ω → ℕ → Bool) (f : Ω → ℝ) (y : Cube b) :
    √(μ.real (atom b spin y))*rms b μ spin f y = √(moment (μ.restrict (atom b spin y)) f) := by
  unfold rms
  by_cases hz : μ (atom b spin y) = 0
  · simp [measureReal_def,hz,moment,Measure.restrict_eq_zero.mpr hz]
  rw [← sqrt_mul measureReal_nonneg, measureReal_def,
    mul_div_cancel₀ _ (ENNReal.toReal_pos hz (measure_ne_top _ _)).ne']

theorem rms_square (b : ℕ) (μ : Measure Ω) [IsFiniteMeasure μ] (spin : Ω → ℕ → Bool) (f : Ω → ℝ) (y : Cube b) :
    μ.real (atom b spin y)*(rms b μ spin f y)^2 = moment (μ.restrict (atom b spin y)) f := by
  have h := congrArg (· ^ 2) (rms_mul b μ spin f y)
  simpa only [mul_pow,Real.sq_sqrt measureReal_nonneg,Real.sq_sqrt (moment_nonneg _ _)] using h

theorem rms_difference (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) (b : ℕ)
    (spin : Ω → ℕ → Bool) (y : Cube b) :
    μ.real (atom b spin y)*(rms b μ spin f y-rms b μ spin g y)^2 ≤
      moment (μ.restrict (atom b spin y)) (f-g) := by
  refine le_trans (le_of_eq ?_) (rms_diff (hf.restrict _) (hg.restrict _))
  rw [← rms_mul,← rms_mul,← mul_sub,mul_pow,Real.sq_sqrt measureReal_nonneg]

theorem rms_cube (hδ : 0 < δ) (hq : 0 ≤ q) (hu : q ≤ 1)
    (F K J : Cube b → ℝ) (i : Fin b)
    (he : ∀ y, J (update y i true) = J (update y i false)) :
    BranchCube.expect b q (cost q F i) ≤
      (1+δ)*BranchCube.expect b q (fun y => if y i then (F y-K y)^2 else 0) +
      (2*(1+1/δ))*(BranchCube.expect b q (fun y => if y i then (K y-J y)^2 else 0) +
        q*BranchCube.expect b q (fun y => if y i then 0 else (F y-J y)^2)) := by
  have ha := sub_nonneg.mpr hu
  rw [average_bit q (fun y => if y i then (F y-K y)^2 else 0) i,
      average_bit q (fun y => if y i then (K y-J y)^2 else 0) i,
      average_bit q (fun y => if y i then 0 else (F y-J y)^2) i]
  simp only [BranchCube.expect,update_self,Bool.false_eq_true,if_false,if_true,mul_sum,
    ← sum_add_distrib,mul_zero,zero_add,add_zero]
  refine sum_le_sum fun y _ => ?_
  rw [mul_left_comm (1+δ),mul_left_comm q (mass b q y),← mul_add (mass b q y),
    mul_left_comm (2*(1+1/δ)),← mul_add]
  apply mul_le_mul_of_nonneg_left _ (mass_nonneg hq hu _)
  let u := F (update y i true)-K (update y i true)
  let v := K (update y i true)-J (update y i true)
  let w := J (update y i false)-F (update y i false)
  have ht : cost q F i y = q*(1-q)*(u+(v+w))^2 := by
    unfold cost u v w
    rw [he]; ring
  rw [ht,show (F (update y i false)-J (update y i false))^2 = w^2 by unfold w; ring]
  change _ ≤ (1+δ)*(q*u^2)+(2*(1+1/δ))*(q*v^2+q*((1-q)*w^2))
  calc
    _ ≤ q*(1-q)*((1+δ)*u^2+(1+1/δ)*(v+w)^2) :=
      mul_le_mul_of_nonneg_left (scaled_young hδ u (v+w)) (by positivity)
    _ ≤ q*(1-q)*((1+δ)*u^2+(1+1/δ)*(2*(v^2+w^2))) := by
      gcongr
      linarith only [sq_nonneg (v-w)]
    _ = (1+δ)*(q*(1-q)*u^2)+2*(1+1/δ)*(q*(1-q)*v^2+q*((1-q)*w^2)) := by ring
    _ ≤ _ := by
      have hl : q*(1-q) ≤ q := by linarith only [sq_nonneg q]
      gcongr

end
end Transition.BranchHeap
#print axioms Transition.BranchHeap.rms_cube
