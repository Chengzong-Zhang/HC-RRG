import Transition.BranchHeapDeath
namespace Transition.BranchHeap
open Classical MeasureTheory BranchCube BranchFiltration Finset Function Real
open scoped ENNReal
noncomputable section
set_option maxHeartbeats 1000000
set_option linter.unusedSectionVars false

variable {Ω : Type} [m : MeasurableSpace Ω] {b : ℕ} {l q : ℝ}
  {spin : Ω → ℕ → Bool} {T : ℕ → Ω → Ω} {M : Labels Ω} {μ : Measure Ω}
  [IsFiniteMeasure μ] {S : Set Ω} {f : Ω → ℝ}


theorem PacketLaw.estimate (H : PacketLaw b q μ spin) (hs : Measurable spin)
    (k : ℕ) (i : Fin b) (ht : Measurable (T (b*k+i.val)))
    (hf : Measurable f) (hf₂ : MemLp f 2 μ)
    (hb : 128*exp 32 ≤ (b:ℝ)) (hl : 0 ≤ l) (hu : l ≤ 2)
    (hq : 0 < q) (hq' : q < 1) (he : l*(1-q)^(b+1) = q)
    (hi : ∀ᵐ x ∂μ, ∀ w, w ≠ b*k+i.val → spin (T (b*k+i.val) x) w = spin x w)
    (hd : (μ.restrict (occupied spin (b*k+i.val))).map (T (b*k+i.val)) =
      ENNReal.ofReal l • μ.restrict (legal b spin (b*k+i.val))) :
    C b q μ spin f k i ≤ 2*D μ spin T f (b*k+i.val) + W b q μ spin f (b*k+i.val+1)/2 := by
  let v := b*k+i.val
  let A := fun x => coeff q (spin x v)*grad b μ spin f k i x*f x
  let B := fun x => penalty b l q (childGrad b μ spin f k i (past b spin (v+1) x))
    (packet b spin (v+1) x)*f x
  let G := fun x => (1-q)*grad b μ spin f k i x
  let g := fun x => G x*f x
  have hb' : 0 < b := by exact_mod_cast (lt_of_lt_of_le (by positivity : (0:ℝ) < 128*exp 32) hb)
  have hfi := hf₂.integrable (by norm_num)
  have hm (j) := (past_meas hs b j).prodMk (packet_meas hs b j)
  have hA : Integrable A μ :=
    finite_integrable _ (hm k) hfi (fun t => coeff q (t.2 i)*gradAt b μ spin f k i t.1 t.2)
  have hB : Integrable B μ := finite_integrable _ (hm (v+1)) hfi
    (fun t => penalty b l q (childGrad b μ spin f k i t.1) t.2)
  have hG : Measurable G :=
    (measurable_of_finite (fun t : History b k × Cube b =>
      (1-q)*gradAt b μ spin f k i t.1 t.2)).comp (hm k)
  have hg : Integrable g μ :=
    finite_integrable _ (hm k) hfi (fun t => (1-q)*gradAt b μ spin f k i t.1 t.2)
  have hg₂ : Integrable (fun x => (G x)^2) μ := by
    simpa only [mul_one] using finite_integrable _ (hm k) (integrable_const (μ:=μ) (1:ℝ))
      (fun t => ((1-q)*gradAt b μ spin f k i t.1 t.2)^2)
  have hgi : ∀ᵐ x ∂μ, G (T v x) = G x := by
    filter_upwards [hi] with x hx
    exact congrArg ((1-q)*·) (grad_unchanged (μ:=μ) (f:=f) hb' hx)
  have hdeath := death_estimate hs ht hl hf hf₂ hG hg hg₂ hgi hd
  have hsq : (∫ x in occupied spin v, (G x)^2 ∂μ) = (1-q)*C b q μ spin f k i := by
    rw [← integral_indicator (meas_occ hs v)]
    simpa only [occupied,Set.indicator_apply,Set.mem_setOf_eq,G,v] using H.grad_sq1 hs f k i
  rw [hsq] at hdeath
  have hc : 0 ≤ C b q μ spin f k i := by
    unfold C
    refine sum_nonneg fun h _ => mul_nonneg measureReal_nonneg ?_
    have ⟨hr,hu'⟩ := rate_bounds h hq.le hq'.le
    exact sum_nonneg fun y _ => mul_nonneg (mass_nonneg hr hu' _)
      (mul_nonneg (mul_nonneg hr (sub_nonneg.mpr hu')) (sq_nonneg _))
  have hA' : (∫ x, A x ∂μ) = C b q μ spin f k i := H.grad_id hs hfi k i
  have hB' : (∫ x, B x ∂μ) ≤ C b q μ spin f k i/4 + W b q μ spin f (v+1)/4 :=
    H.grad_penalty hs hfi hb hl hu hq hq' he k i
  have hcanc : (∫ x, A x ∂μ) - (∫ x, B x ∂μ) =
      (∫ x in occupied spin v, g x ∂μ) - l*(∫ x in legal b spin v, g x ∂μ) := by
    rw [← integral_sub hA hB,← integral_indicator (meas_occ hs v),
      ← integral_indicator (legal_meas hs b v),← integral_const_mul,
      ← integral_sub (hg.indicator (meas_occ hs v)) ((hg.indicator (legal_meas hs b v)).const_mul l)]
    exact integral_congr_ae (Filter.Eventually.of_forall (cancel hb' l q μ spin f k i))
  rw [hA'] at hcanc
  change C b q μ spin f k i ≤ 2*D μ spin T f v + W b q μ spin f (v+1)/2
  unfold g at hcanc
  linarith only [hcanc,hB',hdeath,mul_nonneg hq.le hc]

end
end Transition.BranchHeap
#print axioms Transition.BranchHeap.PacketLaw.estimate
