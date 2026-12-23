import Transition.RateBandRoot
namespace Transition.BranchHeap.Pure
noncomputable section
open Classical Function Finset MeasureTheory Band
open scoped ENNReal
set_option maxHeartbeats 1000000
variable {V : Type} {d : ℕ} {G : SimpleGraph V} {N : V → Fin d → V}
  {l : ℝ} {μ : Measure (V → Bool)} {v : V}

def vacantAt (N : V → Fin d → V) (v : V) := {x | x v = false ∧ available N v x}
def occupiedAt (v : V) := {x : V → Bool | x v = true}
def put (v : V) (x : V → Bool) := update x v true

theorem put_meas (v : V) : Measurable[Band.outside {v}] (put v) := by
  have he : put v = fun s => plug {v} s (fun _ => true) := by
    funext s w
    by_cases h : w = v
    · subst w; simp [plug,put]
    simp [plug,put,h,update_of_ne h]
  rw [he]
  letI := Band.outside {v}
  exact measurable_pi_lambda _ (plug_measurable _)

theorem meas_available (N : V → Fin d → V) (v : V) : MeasurableSet {s | available N v s} := by
  simp only [available,Set.setOf_forall]
  exact MeasurableSet.iInter fun j => measurable_pi_apply (N v j) (measurableSet_singleton _)

theorem meas_vacant (N : V → Fin d → V) (v : V) : MeasurableSet (vacantAt N v) :=
  ((show Measurable (fun x : V → Bool => x v) from measurable_pi_apply v) (measurableSet_singleton false)).inter (meas_available N v)

theorem meas_occupied (v : V) : MeasurableSet (occupiedAt v) :=
  (show Measurable (fun x : V → Bool => x v) from measurable_pi_apply v) (measurableSet_singleton true)

theorem off_available (h : TreePorts G N) (v : V) :
    MeasurableSet[Band.outside {v}] {s | available N v s} := by
  have he : {s | available N v s} = (put v) ⁻¹' {s | available N v s} := by
    ext s
    simp only [available,Set.mem_setOf_eq,Set.mem_preimage,put]
    exact forall_congr' fun j => by rw [update_of_ne (h.adj v j).ne.symm]
  rw [he]
  exact put_meas _ (meas_available _ _)

def single (v : V) (c : Bool) : ↑({v} : Finset V) → Bool := fun _ => c

theorem single_ratio (h : TreePorts G N) (v : V) (s : V → Bool) (l : ℝ) :
    spec N l {v} s (single v true) =
      if available N v s then l * spec N l {v} s (single v false) else 0 := by
  have hf : legalWeight N l {v} (plug {v} s (single v false)) = 1 := W_empty N l _ _
  have he : Band.legal N {v} (plug {v} s (single v true)) ↔ available N v s := by
    simp only [Band.legal,Finset.mem_singleton,forall_eq,available]
    apply forall_congr'
    intro j
    simp [plug,single,(h.adj v j).ne.symm]
  rw [spec,spec,hf,legalWeight,he]
  split <;> simp [Finset.filter_singleton,plug,single,div_eq_mul_inv]



theorem single_test (hg : Gibbs N μ l) (v : V) (c : Bool)
    {S : Set (V → Bool)} (hs : MeasurableSet[Band.outside {v}] S) :
    (∫ s, spec N l {v} s (single v c) * S.indicator (fun _ => (1:ℝ)) s ∂μ) =
      μ.real (S ∩ {s | s v = c}) := by
  let F := fun x : ↑({v} : Finset V) → Bool => if x = single v c then (1:ℝ) else 0
  let g := S.indicator (fun _ => (1:ℝ))
  have hi : Measurable[Band.outside {v}] g := by
    letI := Band.outside {v}
    exact measurable_const.indicator hs
  have h := (hg {v}).2 F g hi (by intro s; unfold g; rw [Set.indicator_apply]; split <;> norm_num)
  simp only [F,mul_ite,mul_one,mul_zero,sum_ite_eq',if_pos (mem_univ _)] at h
  refine h.trans ?_
  have he : (fun s => (if readSpin {v} s = single v c then (1:ℝ) else 0)*g s) =
      (S ∩ {s | s v = c}).indicator (fun _ => (1:ℝ)) := by
    funext s
    have ht : readSpin {v} s = single v c ↔ s v = c := by
      simp [readSpin,funext_iff,Subtype.forall,single]
    simp only [ht,g,Set.indicator_apply,Set.mem_inter_iff,Set.mem_setOf_eq]
    split_ifs <;> simp_all
  rw [he,integral_indicator ((outside_sub _ _ hs).inter
    (show MeasurableSet {s : V → Bool | s v = c} from (show Measurable (fun x : V → Bool => x v) from measurable_pi_apply v) (measurableSet_singleton _))),
    integral_const,measureReal_def,Measure.restrict_apply_univ,smul_eq_mul,mul_one]
  rfl

theorem gibbs_balance [IsProbabilityMeasure μ] (h : TreePorts G N) (hg : Gibbs N μ l) (hl : 0 ≤ l) (v : V) :
    μ.restrict (occupiedAt v) =
      ENNReal.ofReal l • (μ.restrict (vacantAt N v)).map (put v) := by
  ext A hA
  let S := (put v) ⁻¹' A
  let E := {s | available N v s}
  have hs : MeasurableSet[Band.outside {v}] S := put_meas v hA
  have h₁ := single_test hg v true hs
  have h₂ := single_test hg v false (hs.inter (off_available h v))
  have he : A ∩ occupiedAt v = S ∩ {s | s v = true} := by
    ext s
    refine and_congr_left fun ht => ?_
    have hr : put v s = s := by rw [put,← ht,update_eq_self]
    simp only [S,Set.mem_preimage,hr]
  rw [Measure.restrict_apply hA,he,Measure.smul_apply,smul_eq_mul,
    Measure.map_apply ((put_meas v).mono (outside_sub _) le_rfl) hA,
    Measure.restrict_apply ((put_meas v).mono (outside_sub _) le_rfl hA)]
  apply (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _)
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _))).mp
  rw [ENNReal.toReal_mul,ENNReal.toReal_ofReal hl]
  have hr : S ∩ vacantAt N v = S ∩ E ∩ {s | s v = false} := by
    ext x
    simp only [Set.mem_inter_iff,vacantAt,E,Set.mem_setOf_eq]; tauto
  change μ.real (S ∩ {s | s v = true}) = l * μ.real (S ∩ vacantAt N v)
  rw [hr,← h₁,← h₂,← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun s => ?_)
  simp only [single_ratio h]
  simp only [Set.indicator_apply,Set.mem_inter_iff,Set.mem_setOf_eq,E]
  split_ifs <;> simp_all only [and_true,true_and,false_and,and_false,mul_zero,zero_mul,mul_one,mul_assoc,not_true_eq_false]

end
end Transition.BranchHeap.Pure
#print axioms Transition.BranchHeap.Pure.gibbs_balance
