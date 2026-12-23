import Transition.BranchHeapDual
namespace Transition.BranchHeap
open Classical MeasureTheory BranchCube BranchFiltration Finset Function Real
open scoped ENNReal
noncomputable section
set_option maxHeartbeats 1000000
set_option linter.unusedSectionVars false

variable {Ω : Type} [m : MeasurableSpace Ω] {b : ℕ} {l q : ℝ}
  {spin : Ω → ℕ → Bool} {T : ℕ → Ω → Ω} {M : Labels Ω} {μ : Measure Ω}
  [IsFiniteMeasure μ] {S : Set Ω} {f : Ω → ℝ}


theorem free_next (hb : 0 < b) (spin : Ω → ℕ → Bool) (v : ℕ) (x : Ω) :
    free (past b spin (v+1) x) ↔ spin x v = false := by
  constructor
  · intro h
    let j : Fin (v+1) := ⟨v/b, Nat.lt_succ_of_le (Nat.div_le_self _ _)⟩
    let i : Fin b := ⟨v%b, Nat.mod_lt _ hb⟩
    have he : b*j.val+i.val = v := (Nat.div_add_mod v b)
    simpa only [past,packet,he] using h j i (congrArg (· + 1) he)
  · intro h j i he
    simp only [past,packet,Nat.succ.inj he,h]

def penalty (b : ℕ) (l q : ℝ) (z : ℝ) (y : Cube b) :=
  ((if y = fun _ => false then l*(1-q) else 0)-q)*z

theorem penalty_le (hb : 128*exp 32 ≤ (b:ℝ)) (hl : 0 ≤ l) (hu : l ≤ 2)
    (hq : 0 < q) (hq' : q < 1) (he : l*(1-q)^(b+1) = q)
    (z : ℝ) (g : Cube b → ℝ) :
    BranchCube.expect b q (fun y => penalty b l q z y*g y) ≤
      q*z^2/4 + energy b q g/4 := by
  have hrew : BranchCube.expect b q (fun y => penalty b l q z y*g y) =
      q*z*(g (fun _ => false)-BranchCube.expect b q g) := by
    have hmass : mass b q (fun _ => false) = (1-q)^b := by simp [mass]
    have hz (y : Cube b) : mass b q y * (penalty b l q z y*g y) =
        (if y = fun _ => false then (mass b q y*l*(1-q)*z*g y) else 0) -
        q*z*(mass b q y*g y) := by
      unfold penalty
      split <;> ring
    unfold BranchCube.expect
    simp_rw [hz]
    rw [sum_sub_distrib,sum_ite_eq',if_pos (mem_univ _),← mul_sum,hmass]
    rw [pow_succ] at he
    linarith only [congrArg (fun x => x*z*g (fun _ => false)) he]
  rw [hrew]
  let t := g (fun _ => false)-BranchCube.expect b q g
  have hc : q*t^2 ≤ energy b q g/4 := by
    have hrec := branch_factor hb hl hu hq.le hq'.le he
    have htrace := centered_trace hq.le hq'.le g
    have hpow : q ≤ l*(1-q)^b := by
      rw [pow_succ,← mul_assoc] at he
      nlinarith only [he,mul_nonneg hq.le (mul_nonneg hl (pow_nonneg (sub_nonneg.mpr hq'.le) b))]
    exact le_trans (mul_le_mul_of_nonneg_right hpow (sq_nonneg _)) (by
      unfold t
      linarith only [mul_le_mul_of_nonneg_left htrace hl,
        mul_le_mul_of_nonneg_right hrec (energy_nonneg hq.le hq'.le g)])
  change q*z*t ≤ _
  calc
    q*z*t = q*z^2/4+q*t^2-q*(z-2*t)^2/4 := by ring
    _ ≤ q*z^2/4+q*t^2 := sub_le_self _ (by positivity)
    _ ≤ _ := add_le_add le_rfl hc

theorem PacketLaw.penalty_sum (H : PacketLaw b q μ spin) (hs : Measurable spin)
    (hf : Integrable f μ) (hb : 128*exp 32 ≤ (b:ℝ)) (hl : 0 ≤ l) (hu : l ≤ 2)
    (hq : 0 < q) (hq' : q < 1) (he : l*(1-q)^(b+1) = q)
    (n : ℕ) (a : History b n → ℝ) (ha : ∀ h, ¬ free h → a h = 0) :
    (∫ x, penalty b l q (a (past b spin n x)) (packet b spin n x)*f x ∂μ) ≤
      q*(∫ x, (a (past b spin n x))^2 ∂μ)/4 + W b q μ spin f n/4 := by
  have hp := H.pairing hs hf n (fun h => penalty b l q (a h))
  have he' := integral_finite_observation (μ:=μ) _ (past_meas hs b n) (fun h => (a h)^2)
  rw [hp,he',W,mul_sum,sum_div,sum_div,← sum_add_distrib]
  refine sum_le_sum fun h _ => ?_
  change weight b μ spin n h * _ ≤ q*(weight b μ spin n h*_)/4 + _
  by_cases h₀ : free h
  · simp only [rate,if_pos h₀]
    linarith only [mul_le_mul_of_nonneg_left
      (penalty_le hb hl hu hq hq' he (a h) (meanAt b μ spin f n h))
      (show 0 ≤ weight b μ spin n h from measureReal_nonneg)]
  simp [ha h h₀,rate,h₀,BranchCube.expect,energy,cost,penalty]

end
end Transition.BranchHeap
#print axioms Transition.BranchHeap.PacketLaw.penalty_sum
