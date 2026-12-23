import Transition.BranchHeapParts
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


abbrev Site (b : ℕ) := Fin b × Option ℕ
def code (e : Fin b → ℕ → ℕ) (v : Site b) := v.2.elim v.1.val (e v.1)
def off (v : Site b) (j : Fin b) : Site b :=
  (v.1,some (v.2.elim j.val (fun n => b*(n+1)+j.val)))
def bit (x : Forest b) (v : Site b) := v.2.elim (x v.1).1 (x v.1).2
def insertAt (v : Site b) (x : Forest b) : Forest b :=
  fun i => (if (i,none) = v then true else (x i).1,
    fun n => if (i,some n) = v then true else (x i).2 n)
def openAt (v : Site b) : Set (Forest b) :=
  {x | bit x v = false ∧ (∀ u j, off u j = v → bit x u = false) ∧
    ∀ j : Fin b, bit x (off v j) = false}

theorem insertAt_meas (v : Site b) : Measurable (insertAt v) := by
  refine measurable_pi_lambda _ fun i => Measurable.prodMk ?_ ?_
  · by_cases h : (i,none) = v
    · simp only [insertAt,if_pos h]; exact measurable_const
    simp only [insertAt,if_neg h]
    exact measurable_fst.comp (measurable_pi_apply _)
  refine measurable_pi_lambda _ fun n => ?_
  by_cases h : (i,some n) = v
  · simp only [insertAt,if_pos h]; exact measurable_const
  simp only [insertAt,if_neg h]
  exact (measurable_pi_apply n).comp (measurable_snd.comp (measurable_pi_apply _))

theorem bit_meas (v : Site b) : Measurable (fun x : Forest b => bit x v) := by
  rcases v with ⟨i,_|n⟩
  · exact measurable_fst.comp (measurable_pi_apply _)
  exact (measurable_pi_apply n).comp (measurable_snd.comp (measurable_pi_apply _))

theorem openAt_meas (v : Site b) : MeasurableSet (openAt v) := by
  have h (u : Site b) : MeasurableSet {x | bit x u = false} :=
    bit_meas u (measurableSet_singleton _)
  rw [openAt,Set.setOf_and,Set.setOf_and]
  simp only [Set.setOf_forall]
  refine (h _).inter (MeasurableSet.inter ?_ (MeasurableSet.iInter fun j => h _))
  exact MeasurableSet.iInter fun u => MeasurableSet.iInter fun j =>
    MeasurableSet.iInter fun _ => h u

theorem Layer.code_off (H : Layer b l q μ M spin T e) (v : Site b) (j : Fin b) :
    code e (off v j) = b*(code e v+1)+j.val := by
  rcases v with ⟨i,_|n⟩
  · exact H.child i j
  exact H.nested i n j

theorem bit_code (e : Fin b → ℕ → ℕ) (x : ℕ → Bool) (v : Site b) :
    bit (assemble e x) v = x (code e v) := by
  rcases v with ⟨i,_|n⟩ <;> rfl

theorem Layer.open_preimage (H : Layer b l q μ M spin T e) (v : Site b) :
    (assemble e ∘ spin) ⁻¹' openAt v = legal b spin (code e v) := by
  ext x
  simp only [Set.mem_preimage,openAt,legal,Set.mem_setOf_eq,comp_apply,bit_code,H.code_off,
    funext_iff,packet]
  refine and_congr_right fun _ => and_congr ?_ Iff.rfl
  constructor
  · intro h u j he
    obtain ⟨z,rfl⟩ := H.split.2 u
    exact h z j (H.split.1 ((H.code_off z j).trans he))
  exact fun h z j he => h _ j ((H.code_off z j).symm.trans (congrArg (code e) he))

theorem Layer.insert_shift (H : Layer b l q μ M spin T e) (v : Site b) :
    ∀ᵐ x ∂μ.restrict (occupied spin (code e v)),
      insertAt v (assemble e (spin (T (code e v) x))) = assemble e (spin x) := by
  filter_upwards [ae_restrict_mem (meas_occ H.read (code e v)),
    ae_restrict_of_ae (H.untouched (code e v))] with x hx ht
  have he (w : Site b) :
      (if w = v then true else spin (T (code e v) x) (code e w)) = spin x (code e w) := by
    split
    · rename_i hh
      subst w
      exact Eq.symm hx
    rename_i hne
    exact ht _ (fun he => hne (H.split.1 he))
  funext i
  exact Prod.ext (he (i,none)) (funext fun n => he (i,some n))

end
end Transition.BranchHeap
#print axioms Transition.BranchHeap.Layer.insert_shift
