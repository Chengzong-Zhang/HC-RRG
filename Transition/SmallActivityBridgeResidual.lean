import Transition.SmallActivityBridgeToll
import Transition.SmallActivityBridgeFamilyTrace
namespace Transition.Table
noncomputable section
open Classical P8Hardcore Finset Filter
open scoped Topology
set_option maxHeartbeats 1000000
variable {V : Type} {B : ℝ}
open Spread Local Band Empirical MeasureTheory BranchPosterior SimpleGraph
variable {d : ℕ} {N : V → Fin d → V} {o : V} {T : SimpleGraph V}
  {a : Forward N} {ν : Measure (Record V)} {μ : Measure (V → Bool)} {l p q : ℝ}
open BranchFiltration
variable {v : V} {i : Fin d}
open BranchHeap
open scoped ENNReal InnerProductSpace
variable {D U : Set V} {f g : Record V → ℝ} {A : Set (Record V)}

def TraceAt (b : ℕ) (l q r : ℝ) : Prop :=
  ∀ {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]
    (M : Labels Ω) (spin : Ω → ℕ → Bool) (T : ℕ → Ω → Ω) (e : Fin b → ℕ → ℕ),
    Family b l q μ M spin T e → ∀ f : Ω → ℝ, Measurable f → MemLp f 2 μ →
      AEStronglyMeasurable[revealed M spin] f μ →
      (∀ S, MeasurableSet[M.sets] S → (∫ x in S, f x ∂μ) = 0) →
      (∫⁻ x in {x | packet b spin 0 x = fun _ => false}, ENNReal.ofReal ((f x)^2) ∂μ) ≤
        ENNReal.ofReal r * dirichlet μ spin T f

def bill (T : SimpleGraph V) (a : Forward N) (ν : Measure (Record V)) (l : ℝ) (v : V)
    (i : Fin d) := ∑' z : Frond a v i, toll T N ν l v z

namespace Heap
variable (H : Heap a v i) (hs : TreeShape a)
theorem empty_event :
    {x | BranchHeap.packet (d-1) (listedSpin (H.embedding hs)) 0 x = fun _ => false} ∩ freeSet N v =
      freeSet N v ∩ freeSet N (N v i) := by
  rw [neighbor_free a v i (fun _ ht => ht.1),Set.inter_eq_self_of_subset_left
      (show freeSet N v ⊆ bit (N v i) false from fun _ ht => ht.2 i),Set.inter_comm]
  simp only [BranchHeap.packet,funext_iff,mul_zero,zero_add,listedSpin,H.embed_root,bit,Set.mem_setOf_eq]

variable [Countable V] [IsProbabilityMeasure ν] (h : Mixing T N a ν l p q)

include h in
theorem dirichlet_bill (hb : ∀ᵐ t ∂ν, Bounded B t) (ht : Summable (toll T N ν l v)) :
    (ENNReal.ofReal l * ν (freeSet N v)) * dirichlet (slice ν N v) (listedSpin (H.embedding hs))
      (fun n => shift (H.embedding hs n)) (fluct ν (Frond a v i) v) = ENNReal.ofReal (bill T a ν l v i) := by
  have he : bill T a ν l v i = ∑' n, toll T N ν l v (H.embedding hs n) := by
    unfold bill
    rw [← H.range_embedding hs]
    exact ((Equiv.ofInjective _ (H.embedding hs).injective).tsum_eq (fun z => toll T N ν l v z.val)).symm
  rw [he,ENNReal.ofReal_tsum_of_nonneg (fun _ => toll_nn _ _ _ _ _ _)
    (ht.comp_injective (H.embedding hs).injective),BranchHeap.dirichlet,← ENNReal.tsum_mul_left]
  refine tsum_congr fun n => ?_
  exact (toll_slice h hb ((H.range_embedding hs).le (Set.mem_range_self n))).symm

include h in
theorem empty_slice (hf : MemLp f 2 ν) :
    (ENNReal.ofReal l * ν (freeSet N v)) *
      (∫⁻ t in {x | BranchHeap.packet (d-1) (listedSpin (H.embedding hs)) 0 x = fun _ => false},
        ENNReal.ofReal ((f t)^2) ∂slice ν N v) =
      ENNReal.ofReal (l * ∫ t in freeSet N v ∩ freeSet N (N v i), (f t)^2 ∂ν) := by
  have hm : MeasurableSet {x | BranchHeap.packet (d-1) (listedSpin (H.embedding hs)) 0 x = fun _ => false} :=
    (show Measurable (BranchHeap.packet (d-1) (listedSpin (H.embedding hs)) 0) by
      unfold BranchHeap.packet listedSpin; fun_prop) (measurableSet_singleton _)
  rw [slice,Measure.restrict_smul,Measure.restrict_restrict hm,H.empty_event hs,
    lintegral_smul_measure,smul_eq_mul,← mul_assoc,mul_assoc (ENNReal.ofReal l) (ν (freeSet N v)),
    ENNReal.mul_inv_cancel (h.free_probability v).ne' (measure_ne_top _ _),mul_one,
    ENNReal.ofReal_mul h.rev.positive.le,
    ofReal_integral_eq_lintegral_ofReal hf.integrable_sq.integrableOn
      (Eventually.of_forall fun t => sq_nonneg (f t))]

include h in
theorem residual {r : ℝ} (hr : TraceAt (d-1) l q r)
    (hb : ∀ᵐ t ∂ν, Bounded B t) (ht : Summable (toll T N ν l v))
    (hm : AEStronglyMeasurable[revealed (invariantLabels (slice ν N v) (Frond a v i))
      (listedSpin (H.embedding hs))] (mark v) (slice ν N v)) (hr' : 0 ≤ r) :
    l * (∫ t in freeSet N v ∩ freeSet N (N v i), (fluct ν (Frond a v i) v t)^2 ∂ν) ≤
      r * bill T a ν l v i := by
  letI := h.slice_prob v
  have hf := mark_mem hb v
  have hu := hr _ _ _ _ _ (H.family hs h) _ (fluct_measurable _ _ _)
    (fluct_mem_slice hf _ (h.free_probability _))
    (hm.sub (proj_seen _ _).aestronglyMeasurable)
    (fluct_centered hf (stable_free h.rev (fun _ h => frond_far hs h)))
  have hv := mul_le_mul_left' hu (ENNReal.ofReal l * ν (freeSet N v))
  rw [H.empty_slice hs h (fluct_mem hf _),mul_left_comm _ (ENNReal.ofReal r),
    H.dirichlet_bill hs h hb ht,← ENNReal.ofReal_mul hr'] at hv
  exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hr'
    (tsum_nonneg fun _ => toll_nn _ _ _ _ _ _))).mp hv
end Heap
end
end Transition.Table
#print axioms Transition.Table.Heap.residual
