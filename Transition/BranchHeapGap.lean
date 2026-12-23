import Transition.BranchHeapCost
import Transition.BranchHeapExhaust
namespace Transition.BranchHeap
open Classical MeasureTheory BranchCube BranchFiltration Finset Function Real
open scoped ENNReal
noncomputable section
set_option maxHeartbeats 1000000
set_option linter.unusedSectionVars false

variable {Ω : Type} [m : MeasurableSpace Ω] {b : ℕ} {l q : ℝ}
  {spin : Ω → ℕ → Bool} {T : ℕ → Ω → Ω} {M : Labels Ω} {μ : Measure Ω}
  [IsFiniteMeasure μ] {S : Set Ω} {f : Ω → ℝ}

open Filter
open scoped Topology

theorem Law.finite_gap (H : Law b l q μ M spin T)
    (hf : Measurable f) (hf₂ : MemLp f 2 μ)
    (hb : 128*exp 32 ≤ (b:ℝ)) (hl : 0 ≤ l) (hu : l ≤ 2)
    (hq : 0 < q) (hq' : q < 1) (he : l*(1-q)^(b+1) = q)
    (hc : ∀ S, MeasurableSet[M.sets] S → (∫ x in S, f x ∂μ) = 0)
    {K : Type} [Fintype K] [MeasurableSpace K] [MeasurableSingletonClass K] (L : Ω → K)
    (hL : Measurable[M.sets] L) (n : ℕ) :
    let o := fun x => (L x,past b spin n x)
    (∫⁻ x, ENNReal.ofReal ((historyMean μ o f (o x))^2) ∂μ) ≤
      4*dirichlet μ spin T f := by
  intro o
  have hL' : Measurable L := hL.mono H.sub le_rfl
  have hpm := past_meas H.read b n
  have ho : Measurable o := hL'.prodMk hpm
  rw [integral_square_finite ho,Fintype.sum_prod_type,
    ENNReal.ofReal_sum_of_nonneg (fun i _ => sum_nonneg fun j _ =>
      mul_nonneg measureReal_nonneg (sq_nonneg _)),
    ← split_cost (T:=T) L hL' H.read, mul_sum]
  refine sum_le_sum fun i _ => ?_
  have hi : MeasurableSet[M.sets] (historyAtom L i) := hL (measurableSet_singleton _)
  refine le_trans ?_ (H.V_cost hi hf hf₂ hb hl hu hq hq' he (hc _ hi) n)
  apply le_of_eq
  apply congrArg
  refine sum_congr rfl fun j _ => ?_
  have hj : MeasurableSet (historyAtom (past b spin n) j) := hpm (measurableSet_singleton _)
  unfold o weight historyMean
  rw [history_pair_atom,Measure.restrict_apply hj,Measure.restrict_restrict hj,
    Set.inter_comm (historyAtom (past b spin n) j),measureReal_def,measureReal_def,
    Measure.restrict_apply hj,Set.inter_comm (historyAtom (past b spin n) j)]

theorem Law.gap (H : Law b l q μ M spin T)
    (hf : Measurable f) (hf₂ : MemLp f 2 μ)
    (hb : 128*exp 32 ≤ (b:ℝ)) (hl : 0 ≤ l) (hu : l ≤ 2)
    (hq : 0 < q) (hq' : q < 1) (he : l*(1-q)^(b+1) = q)
    (hc : ∀ S, MeasurableSet[M.sets] S → (∫ x in S, f x ∂μ) = 0)
    (hF : AEStronglyMeasurable[revealed M spin] f μ) :
    (∫⁻ x, ENNReal.ofReal ((f x)^2) ∂μ) ≤ 4*dirichlet μ spin T f := by
  have hb' : 0 < b := by exact_mod_cast (lt_of_lt_of_le (by positivity : (0:ℝ) < 128*exp 32) hb)
  obtain ⟨t,ht,htend⟩ := H.exhaustion hb' (hf₂.integrable (by norm_num)) hF
  let o := observation b spin t
  let g := fun n x => ENNReal.ofReal ((historyMean μ (o n) f (o n x))^2)
  have hg (n : ℕ) : Measurable (g n) := by
    have ho : Measurable (o n) := (readLabel_meas t (fun i => H.sub _ (ht i)) n).prodMk
      (past_meas H.read b n)
    exact (((measurable_of_finite (historyMean μ (o n) f)).comp ho).pow_const 2).ennreal_ofReal
  have he' : (fun x => ENNReal.ofReal ((f x)^2)) =ᵐ[μ] fun x => liminf (fun n => g n x) atTop := by
    filter_upwards [htend] with x hx
    exact (ENNReal.tendsto_ofReal (hx.pow 2)).liminf_eq.symm
  rw [lintegral_congr_ae he']
  refine (lintegral_liminf_le hg).trans ?_
  refine liminf_le_of_le (h:=?_) 
  · intro a ha
    obtain ⟨n,hn⟩ := ha.exists
    have hm : Measurable[M.sets] (readLabel t n) :=
      @readLabel_meas Ω M.sets t ht n
    exact hn.trans (H.finite_gap hf hf₂ hb hl hu hq hq' he hc _ hm n)

end
end Transition.BranchHeap
#print axioms Transition.BranchHeap.Law.gap
