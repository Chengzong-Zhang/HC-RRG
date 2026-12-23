import Transition.BranchHeapControl
import Transition.SmallActivityBridgeFamilyTrace
namespace Transition.BranchHeap
open Classical MeasureTheory BranchCube BranchFiltration Finset Function Real
open scoped ENNReal
noncomputable section
set_option maxHeartbeats 1000000
set_option linter.unusedSectionVars false

variable {Ω : Type} [m : MeasurableSpace Ω] {b : ℕ} {l q : ℝ}
  {spin : Ω → ℕ → Bool} {T : ℕ → Ω → Ω} {M : Labels Ω} {μ : Measure Ω}
  [IsFiniteMeasure μ] {S : Set Ω} {f : Ω → ℝ}

variable {e : Fin b → ℕ → ℕ} {g : Ω → ℝ} 


theorem step_nonneg (p : Params b q l) {δ R : ℝ} (hδ : 0 < δ) (hR : 0 ≤ R) :
    0 ≤ traceStep (reciprocal b q 0) q ((1-q)^b) l δ R := by
  have hr := reciprocal_pos p.lower.le p.upper.le b 0
  have hl := p.pos
  have hq := p.lower
  have hp := sub_pos.mpr p.upper
  unfold traceStep
  positivity

theorem Layer.energy_sum (H : Layer b l q μ M spin T e) (p : Params b q l)
    {δ R : ℝ} (hδ : 0 < δ) (hR : 0 ≤ R)
    (hc : ∀ i : Fin b, TraceBound b (μ.restrict (slice spin i.val false)) (outside μ T (e i))
      (subspin spin (e i)) (T ∘ e i) R)
    (hf : Measurable f) (hf₂ : MemLp f 2 μ)
    (hF : AEStronglyMeasurable[revealed M spin] f μ)
    (hd : dirichlet μ spin T f ≠ ∞) :
    μ.real Set.univ * energy b q (rms b μ spin f) ≤
      ((1+δ)+2*(1+1/δ)*(4*q+l*R))*(dirichlet μ spin T f).toReal := by
  have hl := p.pos
  have hq := p.lower
  have hb := H.branch_total f
  have ha (i : Fin b) : branchCost μ spin T (e i) f ≠ ∞ :=
    ne_top_of_le_ne_top hd ((single_le_sum (f:=fun j => branchCost μ spin T (e j) f)
      (fun _ _ => zero_le _) (mem_univ i)).trans hb)
  rw [energy,mul_sum]
  refine (sum_le_sum (s:=univ) fun i _ => H.control p hδ hR hf hf₂ hF i (ha i) (hc i)).trans ?_
  rw [sum_add_distrib,← mul_sum,← mul_sum,add_mul (1+δ)]
  exact add_le_add
    (mul_le_mul_of_nonneg_left (sum_real_le hd (root_total (b:=b) f)) (by positivity : 0 ≤ 1+δ))
    (mul_le_mul_of_nonneg_left (sum_real_le hd hb) (by positivity : 0 ≤ 2*(1+1/δ)*(4*q+l*R)))

theorem Layer.iterate (H : Layer b l q μ M spin T e) (p : Params b q l)
    {δ R : ℝ} (hδ : 0 < δ) (hR : 0 ≤ R)
    (hc : ∀ i : Fin b, TraceBound b (μ.restrict (slice spin i.val false)) (outside μ T (e i))
      (subspin spin (e i)) (T ∘ e i) R) :
    TraceBound b μ M spin T (traceStep (reciprocal b q 0) q ((1-q)^b) l δ R) := by
  intro f hf hf₂ hF hzero
  let d := dirichlet μ spin T f
  let R' := traceStep (reciprocal b q 0) q ((1-q)^b) l δ R
  have hp := sub_pos.mpr p.upper
  have hr := reciprocal_pos p.lower.le p.upper.le b 0
  have hl := p.pos
  have hq := p.lower
  have hpos : 0 < R' := by
    unfold R' traceStep
    positivity
  change _ ≤ ENNReal.ofReal R' * d
  by_cases hd : d = ∞
  · rw [hd,ENNReal.mul_top (ENNReal.ofReal_pos.mpr hpos).ne']
    exact le_top
  have hE := H.energy_sum p hδ hR hc hf hf₂ hF hd
  have hV : moment μ f ≤ 4*d.toReal := by
    apply moment_le_cost hd (by norm_num) hf
    rw [ENNReal.ofReal_ofNat]
    exact H.toLaw.gap hf hf₂ p.big p.pos.le p.bounded p.lower p.upper p.fixed hzero hF
  have ht := mul_le_mul_of_nonneg_left
    (trace_unrestricted p.lower.le p.upper.le hδ (rms b μ spin f))
    (show 0 ≤ μ.real Set.univ from measureReal_nonneg)
  rw [H.toLaw.rms_vacant,mul_add (μ.real Set.univ),
    mul_left_comm (μ.real Set.univ) ((1+δ)*reciprocal b q 0),
    mul_left_comm (μ.real Set.univ) ((1+1/δ)*(1-q)^b),H.toLaw.rms_norm hf₂] at ht
  have ht' : moment (μ.restrict (vacant b spin)) f ≤ R'*d.toReal := by
    refine ht.trans ((add_le_add
      (mul_le_mul_of_nonneg_left hE (by positivity : 0 ≤ (1+δ)*reciprocal b q 0))
      (mul_le_mul_of_nonneg_left hV (by positivity : 0 ≤ (1+1/δ)*(1-q)^b))).trans_eq ?_)
    unfold R' traceStep d
    ring
  rw [← ofReal_integral_eq_lintegral_ofReal (hf₂.restrict _).integrable_sq
    (Filter.Eventually.of_forall fun x => sq_nonneg _)]
  refine (ENNReal.ofReal_le_ofReal ht').trans_eq ?_
  rw [ENNReal.ofReal_mul hpos.le,ENNReal.ofReal_toReal hd]

theorem Family.sharp (H : Family b l q μ M spin T e) (p : Params b q l)
    {δ : ℝ} (hδ : 0 < δ) :
    let r := reciprocal b q 0
    let a := (1-q)^b
    TraceBound b μ M spin T (traceStep r q a l δ (traceStep r q a l 1 4)) := by
  intro r a
  apply H.toLayer.iterate p hδ (step_nonneg p one_pos (by norm_num : (0:ℝ) ≤ 4))
  intro i
  have hS := H.toLayer.slice_outside i
  have h := H.subLayer i (slice spin i.val false) hS.1 hS.2 (fun _ h => h)
    _ (outside_sub _ _ (e i)) (fun _ h => h.2)
  exact h.iterate p one_pos (by norm_num) (fun j => (h.below j).trace_coarse p)

theorem family_trace_of_numeric (ha : TraceAsymptotic) : FamilyTrace := by
  intro ε hε
  obtain ⟨B,hB⟩ := ha ε hε
  obtain ⟨n,hn⟩ := exists_nat_gt (128*exp 32)
  refine ⟨max B n,?_⟩
  intro b hb l q hl hu hq hq' he Ω m μ _ M spin T e H f hf hf₂ hF hzero
  have p : Params b q l := ⟨hn.le.trans (Nat.cast_le.mpr (le_trans (le_max_right _ _) hb)),
    hl,by linarith,hq,hq',he⟩
  split
  · exact H.toLaw.trace_coarse p f hf hf₂ hF hzero
  · rename_i hc
    obtain ⟨δ,hδ,hδ'⟩ := hB b (le_trans (le_max_left _ _) hb) l q hl hu hq hq' he (le_of_not_gt hc)
    exact (H.sharp p hδ f hf hf₂ hF hzero).trans
      (mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal hδ') (zero_le _))

end
end Transition.BranchHeap
#print axioms Transition.BranchHeap.family_trace_of_numeric
