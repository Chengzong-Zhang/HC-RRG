import Transition.BranchHeapExterior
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


def vacant (b : ℕ) (spin : Ω → ℕ → Bool) := atom b spin (fun _ => false)

theorem Law.vacant_map (H : Law b l q μ M spin T) (hu : q ≤ 1)
    (hg : Measurable[M.sets] g) :
    (μ.restrict (vacant b spin)).map g = ENNReal.ofReal ((1-q)^b) • μ.map g := by
  have hg' := hg.mono H.sub le_rfl
  have ha : 0 ≤ (1-q)^b := pow_nonneg (sub_nonneg.mpr hu) _
  ext s hs
  rw [Measure.map_apply hg' hs,Measure.restrict_apply (hg' hs),Measure.smul_apply,smul_eq_mul,
    Measure.map_apply hg' hs]
  apply (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _)
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _))).mp
  rw [ENNReal.toReal_mul,ENNReal.toReal_ofReal ha,mul_comm]
  have h := H.root_mass _ (hg hs) (fun _ => false)
  simpa only [vacant,measureReal_def,mass,Bool.false_eq_true,if_false,prod_const,card_univ,
    Fintype.card_fin] using h

theorem Law.vacant_moment (H : Law b l q μ M spin T) (hu : q ≤ 1)
    (hg : Measurable[M.sets] g) :
    moment (μ.restrict (vacant b spin)) g = (1-q)^b * moment μ g := by
  have hg' := hg.mono H.sub le_rfl
  have hsq : Measurable (fun z : ℝ => z^2) := measurable_id.pow_const 2
  have ht := congrArg (fun ν : Measure ℝ => ∫ z, z^2 ∂ν) (H.vacant_map hu hg)
  dsimp only at ht
  rw [integral_map hg'.aemeasurable hsq.aestronglyMeasurable,integral_smul_measure,
    integral_map hg'.aemeasurable hsq.aestronglyMeasurable,smul_eq_mul,
    ENNReal.toReal_ofReal (pow_nonneg (sub_nonneg.mpr hu) _)] at ht
  exact ht

theorem Layer.legal_root (H : Layer b l q μ M spin T e) (i : Fin b) :
    legal b spin i.val = vacant b (subspin spin (e i)) ∩ slice spin i.val false := by
  ext x
  have hp (u : ℕ) (j : Fin b) (he : b*(u+1)+j.val = i.val) : spin x u = false := by
    rw [Nat.mul_succ] at he
    omega
  have he : roots b (subspin spin (e i)) x = packet b spin (i.val+1) x := by
    funext j
    simp only [roots,packet,subspin,mul_zero,zero_add,H.child]
  change (spin x i.val = false ∧ _ ∧ _) ↔
    roots b (subspin spin (e i)) x = (fun _ => false) ∧ spin x i.val = false
  rw [he]
  tauto

theorem Layer.root_death (H : Layer b l q μ M spin T e) (i : Fin b) :
    (μ.restrict (slice spin i.val true)).map (T i.val) =
      ENNReal.ofReal l • (μ.restrict (slice spin i.val false)).restrict
        (vacant b (subspin spin (e i))) := by
  rw [Measure.restrict_restrict (show MeasurableSet (vacant b (subspin spin (e i))) from
    atom_meas (H.below i).read _ _),← H.legal_root i]
  exact H.death i.val

theorem Layer.mask_outside (H : Layer b l q μ M spin T e) (i : Fin b) (y : Cube b) :
    MeasurableSet[(outside μ T (e i)).sets] (atom b spin y) := by
  have hm : Measurable[(outside μ T (e i)).sets] (roots b spin) := by
    have hj := H.root_outside i
    letI := (outside μ T (e i)).sets
    refine measurable_pi_lambda _ fun j => ?_
    simpa only [roots,packet,mul_zero,zero_add] using hj j
  exact hm (measurableSet_singleton y)

theorem Layer.mask_death (H : Layer b l q μ M spin T e) (i : Fin b) (y : Cube b) :
    (μ.restrict (atom b spin (update y i true))).map (T i.val) =
      ENNReal.ofReal l • (μ.restrict (atom b spin (update y i false))).restrict
        (vacant b (subspin spin (e i))) := by
  let U := atom b spin (update y i true)
  let Z := atom b spin (update y i false)
  let A := vacant b (subspin spin (e i))
  let ν := μ.restrict (slice spin i.val true)
  have hu : U ⊆ slice spin i.val true := fun x hx => (atom_bit hx i).trans (update_self _ _ _)
  have hz : Z ⊆ slice spin i.val false := fun x hx => (atom_bit hx i).trans (update_self _ _ _)
  have hZ : MeasurableSet Z := atom_meas H.read _ _
  have he : U =ᵐ[ν] T i.val ⁻¹' Z := by
    have hx : ∀ᵐ x ∂ν, T i.val x ∈ slice spin i.val false := by
      apply ae_of_ae_map (H.toggle _).aemeasurable
      unfold ν
      rw [H.root_death]
      exact Measure.ae_smul_measure (ae_restrict_of_ae (ae_restrict_mem (slice_meas H.read _ _))) _
    filter_upwards [hx,ae_restrict_mem (slice_meas H.read _ true),
      ae_restrict_of_ae (H.untouched i.val)] with x hx ht hv
    apply propext
    change roots b spin x = update y i true ↔ roots b spin (T i.val x) = update y i false
    change spin x i.val = true at ht
    change spin (T i.val x) i.val = false at hx
    rw [funext_iff,funext_iff]
    apply forall_congr'
    intro j
    by_cases hj : j = i
    · subst j; simp [roots,packet,hx,ht]
    simp only [roots,packet,mul_zero,zero_add,update_of_ne hj,hv _ (mt Fin.ext hj)]
  rw [← Measure.restrict_restrict_of_subset hu,Measure.restrict_congr_set he,
    ← Measure.restrict_map (H.toggle _) hZ]
  unfold ν
  rw [H.root_death,Measure.restrict_smul,Measure.restrict_comm hZ,
    Measure.restrict_restrict_of_subset hz]

end
end Transition.BranchHeap
#print axioms Transition.BranchHeap.Layer.mask_death
