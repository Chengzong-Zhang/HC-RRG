import Transition.BranchHeapTransfer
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


theorem moment_map {t : Ω → Ω} (ht : Measurable t) (hg : Measurable g)
    (hl : 0 ≤ l) {ν : Measure Ω} (he : μ.map t = ENNReal.ofReal l • ν) :
    moment μ (g ∘ t) = l*moment ν g := by
  unfold moment
  have h := integral_map ht.aemeasurable ((hg.pow_const 2).aestronglyMeasurable (μ:=μ.map t))
  rw [he,integral_smul_measure,ENNReal.toReal_ofReal hl,smul_eq_mul] at h
  exact h.symm

theorem Layer.rms_shift (H : Layer b l q μ M spin T e) (i : Fin b) (y : Cube b)
    (hg : Measurable[(outside μ T (e i)).sets] g) (hl : 0 < l) (hu : q < 1) :
    rms b μ spin (g ∘ T i.val) (update y i true) =
      rms b μ spin g (update y i false) := by
  let U := atom b spin (update y i true)
  let Z := atom b spin (update y i false)
  let A := vacant b (subspin spin (e i))
  have hz : Z ⊆ slice spin i.val false := fun x hx => (atom_bit hx i).trans (update_self _ _ _)
  have hs : MeasurableSet[(outside μ T (e i)).sets] Z := H.mask_outside _ _
  have h := H.first_labels i Z hs.1 hs.2 hz _ (outside_sub μ T (e i)) (fun _ h => h.2)
  have hA : MeasurableSet A := atom_meas h.read _ _
  have he : μ.real U = l*((1-q)^b*μ.real Z) := by
    have hm := congrArg (fun ν : Measure Ω => ν.real Set.univ) (H.mask_death i y)
    dsimp only [measureReal_def] at hm
    rw [Measure.map_apply (H.toggle _) MeasurableSet.univ,Set.preimage_univ,
      Measure.restrict_apply_univ,Measure.smul_apply,smul_eq_mul,Measure.restrict_apply_univ,
      ENNReal.toReal_mul,ENNReal.toReal_ofReal hl.le] at hm
    have hh : (μ.restrict Z).real A = μ.real Z * (1-q)^b := by
      simpa only [vacant,measureReal_def,Measure.restrict_apply_univ,mass,Bool.false_eq_true,
        if_false,prod_const,card_univ,Fintype.card_fin] using h.atom_mass (fun _ => false)
    rw [mul_comm ((1-q)^b),← hh]
    exact hm
  have ha := moment_map (H.toggle i.val) (hg.mono (outside_sub _ _ _) le_rfl) hl.le
    (H.mask_death i y)
  change moment (μ.restrict U) _ = l*moment ((μ.restrict Z).restrict A) g at ha
  have hv : moment ((μ.restrict Z).restrict A) g = (1-q)^b * moment (μ.restrict Z) g :=
    h.vacant_moment hu.le hg
  change √(moment (μ.restrict U) (g ∘ T i.val) / μ.real U) =
    √(moment (μ.restrict Z) g / μ.real Z)
  rw [ha,hv,he,mul_div_mul_left _ _ hl.ne',
    mul_div_mul_left _ _ (pow_pos (sub_pos.mpr hu) _).ne']

theorem Layer.pullback (H : Layer b l q μ M spin T e) (i : Fin b)
    (hg : MemLp g 2 (μ.restrict (slice spin i.val false))) :
    MemLp (g ∘ T i.val) 2 (μ.restrict (slice spin i.val true)) := by
  apply MemLp.comp_of_map _ (H.toggle _).aemeasurable
  rw [H.root_death]
  exact (hg.restrict _).smul_measure ENNReal.ofReal_ne_top

def amp (b : ℕ) (μ : Measure Ω) (spin : Ω → ℕ → Bool) (T : ℕ → Ω → Ω)
    (i : Fin b) (f : Ω → ℝ) (y : Cube b) :=
  if y i then rms b μ spin (f ∘ T i.val) y else rms b μ spin f y

theorem Layer.amp_bound (H : Layer b l q μ M spin T e) (i : Fin b) {δ : ℝ}
    (hl : 0 < l) (hq : 0 ≤ q) (hu : q < 1) (hδ : 0 < δ)
    (hf : Measurable f) (hf₂ : MemLp f 2 μ)
    (hg : Measurable[(outside μ T (e i)).sets] g)
    (hg₂ : MemLp g 2 (μ.restrict (slice spin i.val false))) :
    let ν := μ.restrict (slice spin i.val false)
    let A := vacant b (subspin spin (e i))
    μ.real Set.univ * BranchCube.expect b q (cost q (rms b μ spin f) i) ≤
      (1+δ)*D μ spin T f i.val + (2*(1+1/δ))*(l*moment (ν.restrict A) (f-g) +
        q*moment ν (f-g)) := by
  intro ν A
  have ha := rms_cube hδ hq hu.le (rms b μ spin f) (rms b μ spin (f ∘ T i.val))
    (amp b μ spin T i g) i (fun y => by simpa [amp] using H.rms_shift i y hg hl hu)
  have hu' := H.pullback i (hf₂.restrict _)
  have hj := H.rms_slice i true (hf₂.restrict _) hu'
  have hk := H.rms_slice i true hu' (H.pullback i hg₂)
  have hm := H.rms_slice i false (hf₂.restrict _) hg₂
  have hm' := moment_map (H.toggle i.val) (hf.sub (hg.mono (outside_sub _ _ _) le_rfl))
    hl.le (H.root_death i)
  change moment _ (f ∘ T i.val - g ∘ T i.val) = l*moment (ν.restrict A) (f-g) at hm'
  rw [hm'] at hk
  have h₁ (y : Cube b) : (if y i then (rms b μ spin (f ∘ T i.val) y-amp b μ spin T i g y)^2 else 0) =
      if y i then (rms b μ spin (f ∘ T i.val) y-rms b μ spin (g ∘ T i.val) y)^2 else 0 := by
    unfold amp; cases y i <;> simp
  have h₀ (y : Cube b) : (if y i then 0 else (rms b μ spin f y-amp b μ spin T i g y)^2) =
      if y i = false then (rms b μ spin f y-rms b μ spin g y)^2 else 0 := by
    unfold amp; cases y i <;> simp
  simp_rw [h₁,h₀] at ha
  refine (mul_le_mul_of_nonneg_left ha measureReal_nonneg).trans ?_
  rw [mul_add,mul_left_comm _ (1+δ),mul_left_comm _ (2*(1+1/δ)),mul_add (μ.real Set.univ),
    mul_left_comm _ q]
  exact add_le_add (mul_le_mul_of_nonneg_left hj (by positivity))
    (mul_le_mul_of_nonneg_left (add_le_add hk (mul_le_mul_of_nonneg_left hm hq)) (by positivity))

end
end Transition.BranchHeap
#print axioms Transition.BranchHeap.Layer.amp_bound
