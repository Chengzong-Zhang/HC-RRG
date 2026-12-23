import Transition.BranchHeapUnique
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


abbrev Branch := Bool × (ℕ → Bool)
abbrev Forest (b : ℕ) := Fin b → Branch
def assemble (e : Fin b → ℕ → ℕ) (x : ℕ → Bool) : Forest b :=
  fun i => (x i.val,fun v => x (e i v))

def view (spin : Ω → ℕ → Bool) (e : Fin b → ℕ → ℕ) (i : Fin b) (x : Ω) : Branch :=
  assemble e (spin x) i

theorem view_meas (hs : Measurable spin) (e : Fin b → ℕ → ℕ) (i : Fin b) :
    Measurable (view spin e i) :=
  ((measurable_pi_apply _).comp hs).prodMk
    (measurable_pi_lambda _ fun _ => (measurable_pi_apply _).comp hs)

theorem assemble_meas (e : Fin b → ℕ → ℕ) :
    Measurable (assemble e) := measurable_pi_lambda _ fun i => view_meas measurable_id e i

def StableFor (μ : Measure Ω) (T : ℕ → Ω → Ω) (e : Fin b → ℕ → ℕ)
    (i : Fin b) (S : Set Ω) :=
  MeasurableSet[(outside μ T (e i)).sets] S ∧ (∀ᵐ x ∂μ, T i.val x ∈ S ↔ x ∈ S)

theorem stable_all (μ : Measure Ω) (T : ℕ → Ω → Ω) (e : Fin b → ℕ → ℕ) (i : Fin b) :
    StableFor μ T e i Set.univ :=
  ⟨@MeasurableSet.univ Ω _,Filter.Eventually.of_forall fun _ => Iff.rfl⟩

theorem Layer.view_stable (H : Layer b l q μ M spin T e) {i j : Fin b} (hij : i ≠ j)
    {C : Set Branch} (hc : MeasurableSet C) (hS : StableFor μ T e j S) :
    StableFor μ T e j (S ∩ (view spin e i ⁻¹' C)) := by
  have hm := (view_meas H.read e i) hc
  have he (o : Option ℕ) : ∀ᵐ x ∂μ,
      view spin e i (T (o.elim j.val (e j)) x) = view spin e i x := by
    filter_upwards [H.untouched (o.elim j.val (e j))] with x hx
    have hn (p : Option ℕ) : p.elim i.val (e i) ≠ o.elim j.val (e j) :=
      fun hh => hij (congrArg Prod.fst (H.split.1 (a₁:=(i,p)) (a₂:=(j,o)) hh))
    exact Prod.ext (hx _ (hn none)) (funext fun v => hx _ (hn (some v)))
  refine ⟨⟨hS.1.1.inter hm,fun v => ?_⟩,?_⟩
  · filter_upwards [hS.1.2 v,he (some v)] with x hx ht
    exact and_congr hx (iff_of_eq (congrArg (· ∈ C) ht))
  filter_upwards [hS.2,he none] with x hx ht
  exact and_congr hx (iff_of_eq (congrArg (· ∈ C) ht))

def part (μ : Measure Ω) (spin : Ω → ℕ → Bool) (e : Fin b → ℕ → ℕ)
    (i : Fin b) (c : Bool) :=
  (μ.restrict (slice spin i.val c)).map (subspin spin (e i))

theorem Layer.parts_db (H : Layer b l q μ M spin T e) (i : Fin b)
    (hS : StableFor μ T e i S) :
    part (μ.restrict S) spin e i true =
      ENNReal.ofReal l • (part (μ.restrict S) spin e i false).restrict (vacant b id) := by
  let U := slice spin i.val true
  let Z := slice spin i.val false
  let r := subspin spin (e i)
  have hU : MeasurableSet U := slice_meas H.read _ _
  have hZ : MeasurableSet Z := slice_meas H.read _ _
  have hr : Measurable r := (H.below i).read
  have hA : MeasurableSet (vacant b id) := atom_meas measurable_id _ _
  have hu : (μ.restrict S).restrict U = (μ.restrict U).restrict (T i.val ⁻¹' S) := by
    rw [Measure.restrict_comm hU]
    exact Measure.restrict_congr_set (ae_restrict_of_ae
      (hS.2.mono fun _ h => propext h.symm))
  have he : r =ᵐ[(μ.restrict S).restrict U] r ∘ T i.val := by
    filter_upwards [ae_restrict_of_ae (ae_restrict_of_ae (H.untouched i.val))] with x hx
    exact funext fun v => (hx _ (H.ne_root i i v).symm).symm
  change ((μ.restrict S).restrict U).map r =
    ENNReal.ofReal l • (((μ.restrict S).restrict Z).map r).restrict (vacant b id)
  rw [Measure.map_congr he,← Measure.map_map hr (H.toggle _),hu,
    ← Measure.restrict_map (H.toggle _) hS.1.1,H.root_death i,Measure.restrict_smul,
    Measure.map_smul,Measure.restrict_map hr hA,Measure.restrict_comm hS.1.1,
    Measure.restrict_comm hZ]
  rfl

end
end Transition.BranchHeap
#print axioms Transition.BranchHeap.Layer.parts_db
