import Transition.BranchHeapGibbs
import Transition.SmallActivityBridgeOperator
import Transition.SmallActivityBridgeSandwich
namespace Transition.BranchHeap.Pure
noncomputable section
open Classical Function MeasureTheory Band
open scoped ENNReal
set_option maxHeartbeats 1000000
variable {V : Type} {d : ℕ} {G : SimpleGraph V} {N : V → Fin d → V}
  {l : ℝ} {μ : Measure (V → Bool)} {v : V} {x : V → Bool}

def LegalSpin (N : V → Fin d → V) (x : V → Bool) := ∀ i, x i = true → available N i x

theorem available_update (h : TreePorts G N) (x : V → Bool) (i : V) (b : Bool) :
    available N i (update x i b) ↔ available N i x :=
  forall_congr' fun j => by rw [update_of_ne (h.adj i j).ne.symm]

theorem legal_ae [Countable V] [IsProbabilityMeasure μ]
    (h : TreePorts G N) (hg : Gibbs N μ l) (hl : 0 ≤ l) :
    ∀ᵐ x ∂μ, LegalSpin N x := by
  unfold LegalSpin
  refine ae_all_iff.mpr fun i => ?_
  change ∀ᵐ x ∂μ, x ∈ occupiedAt i → available N i x
  rw [← ae_restrict_iff' (meas_occupied i),gibbs_balance h hg hl i]
  apply Measure.ae_smul_measure
  rw [ae_map_iff ((put_meas i).mono (outside_sub _) le_rfl).aemeasurable (meas_available N i)]
  filter_upwards [ae_restrict_mem (meas_vacant N i)] with y hy
  exact (available_update h _ _ _).mpr hy.2

def step (N : V → Fin d → V) (i : V) (x : V → Bool) :=
  if available N i x then update x i (!x i) else x

theorem step_meas (N : V → Fin d → V) (i : V) : Measurable (step N i) := by
  have hm : Measurable (fun x : V → Bool => !x i) :=
    (measurable_of_countable Bool.not).comp (measurable_pi_apply i)
  exact Measurable.ite (meas_available N i) (setRoot_measurable _ hm) measurable_id

theorem fixed (N : V → Fin d → V) (x : V → Bool) {i j : V} (h : i ≠ j) :
    step N i x j = x j := by
  simp [step,update_of_ne h.symm,ite_apply]

theorem twice (h : TreePorts G N) (x : V → Bool) (i : V) : step N i (step N i x) = x := by
  by_cases hi : available N i x
  · rw [step,step,if_pos hi,if_pos ((available_update h _ _ _).mpr hi)]
    simp
  simp [step,hi]

theorem LegalSpin.step_preserved (h : TreePorts G N) (hx : LegalSpin N x) (i : V) :
    LegalSpin N (step N i x) := by
  by_cases hi : available N i x
  · intro j hj
    by_cases e : i = j
    · subst j
      rw [step,if_pos hi]
      exact (available_update h _ _ _).mpr hi
    rw [fixed N x e] at hj
    intro k
    have hn : i ≠ N j k := by
      intro he
      obtain ⟨t,ht⟩ := h.complete i j (by rw [he]; exact (h.adj j k).symm)
      have hf := hi t
      rw [ht,hj] at hf
      contradiction
    rw [fixed N x hn]
    exact hx j hj k
  rwa [step,if_neg hi]

def run (N : V → Fin d → V) (x : V → Bool) (L : List V) :=
  L.foldl (fun y i => step N i y) x

theorem run_meas (N : V → Fin d → V) (L : List V) : Measurable (fun x => run N x L) := by
  induction L with
  | nil => exact measurable_id
  | cons i L ih => exact ih.comp (step_meas N i)

theorem LegalSpin.run_preserved (h : TreePorts G N) (hx : LegalSpin N x) (L : List V) :
    LegalSpin N (run N x L) := by
  induction L generalizing x with
  | nil => exact hx
  | cons i L ih => exact ih (hx.step_preserved h i)

theorem run_fixed (N : V → Fin d → V) (x : V → Bool) (L : List V) (i : V) (hi : i ∉ L) :
    run N x L i = x i := by
  induction L generalizing x with
  | nil => rfl
  | cons j L ih =>
    simp only [List.mem_cons,not_or] at hi
    exact (ih (step N j x) hi.2).trans (fixed N x (Ne.symm hi.1))

def lift (N : V → Fin d → V) (x : V → Bool) : Table.Record V :=
  (fun i L => run N x L i,fun _ _ => 0)

theorem lift_meas (N : V → Fin d → V) : Measurable (lift N) := by
  refine Measurable.prodMk ?_ measurable_const
  exact measurable_pi_lambda _ fun i =>
    measurable_pi_lambda _ fun L => (measurable_pi_apply i).comp (run_meas N L)

theorem after_lift (N : V → Fin d → V) (x : V → Bool) (L : List V) :
    Table.after L (lift N x) = lift N (run N x L) := by
  simp only [Table.after,lift,run,List.foldl_append]

theorem shift_lift (N : V → Fin d → V) (x : V → Bool) (i : V) :
    Table.shift i (lift N x) = lift N (step N i x) := rfl

theorem consistent (h : TreePorts G N) (hx : LegalSpin N x) :
    Table.Consistent N (lift N x) := by
  constructor
  · intro L M he
    rw [after_lift,after_lift]
    apply congrArg (lift N)
    funext i
    by_cases hi : i ∈ L ++ M
    · exact he i hi
    simp only [List.mem_append,not_or] at hi
    rw [run_fixed N x L i hi.1,run_fixed N x M i hi.2]
  · intro L i
    rw [after_lift,shift_lift,shift_lift,twice h]
  · intro L i
    rw [after_lift,shift_lift]
    let y := run N x L
    have hy : LegalSpin N y := hx.run_preserved h L
    change Table.flag i (lift N (step N i y)) = Table.freeIndicator N i (lift N y)
    have he : Table.legal N i (lift N y) ↔ y i = false ∧ available N i y := Iff.rfl
    unfold Table.freeIndicator Table.flag
    simp only [he,show (lift N (step N i y)).1 i [] = step N i y i from rfl]
    by_cases hi : available N i y
    · simp [step,hi]
    have hf : y i ≠ true := fun he => hi (hy i he)
    simp [step,hi,hf]
  · intro L i j hij
    rw [after_lift,shift_lift]
    exact fixed N _ hij
  · intro L i
    rw [after_lift]
    exact mul_zero _

variable [Countable V]

theorem project (N : V → Fin d → V) (μ : Measure (V → Bool)) :
    (μ.map (lift N)).map Table.spins = μ := by
  rw [Measure.map_map Table.spins_continuous.measurable (lift_meas N)]
  exact Measure.map_id

theorem lifted_reversible [IsProbabilityMeasure μ] (h : TreePorts G N) (hg : Gibbs N μ l)
    (hl : 0 < l) : Table.Reversible N (μ.map (lift N)) l := by
  refine ⟨hl,?_,?_⟩
  · have h1 : ∀ᵐ y ∂μ.map (lift N), LegalSpin N (Table.spins y) :=
      ae_of_ae_map Table.spins_continuous.measurable.aemeasurable
        (by rw [project]; exact legal_ae h hg hl.le)
    have h2 : ∀ᵐ y ∂μ.map (lift N), y = lift N (Table.spins y) := by
      haveI : BorelSpace (Table.Record V) := inferInstance
      haveI : SecondCountableTopology (Table.Record V) := inferInstance
      have hm := measurable_id.prodMk ((lift_meas N).comp Table.spins_continuous.measurable)
      have hc : IsClosed {z : Table.Record V × Table.Record V | z.1 = z.2} :=
        isClosed_eq continuous_fst continuous_snd
      apply (ae_map_iff (lift_meas N).aemeasurable (show MeasurableSet {y | y = lift N (Table.spins y)} from hm hc.measurableSet)).mpr
      exact Filter.Eventually.of_forall fun x => rfl
    filter_upwards [h1,h2] with y hy he
    exact he.symm ▸ consistent h hy
  · intro i
    rw [Table.MeasureDB,Measure.restrict_map (lift_meas N) (Table.occupied_measurable _),
      Measure.restrict_map (lift_meas N) (Table.free_measurable _ _)]
    change (μ.restrict (occupiedAt i)).map (lift N) =
      ENNReal.ofReal l • ((μ.restrict (vacantAt N i)).map (lift N)).map (Table.shift i)
    rw [gibbs_balance h hg hl.le,Measure.map_smul,
      Measure.map_map (lift_meas N) ((put_meas i).mono (outside_sub _) le_rfl),
      Measure.map_map (Table.shift_continuous i).measurable (lift_meas N)]
    congr 1
    apply Measure.map_congr
    filter_upwards [ae_restrict_mem (meas_vacant N i)] with x hx
    simp only [comp_apply,shift_lift,step,if_pos hx.2,hx.1,Bool.not_false,put]

end
end Transition.BranchHeap.Pure
#print axioms Transition.BranchHeap.Pure.lifted_reversible
