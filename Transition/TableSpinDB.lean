import Transition.RateBandRoot
namespace Transition.Table
noncomputable section
open Classical P8Hardcore Finset Filter MeasureTheory Band
open scoped Topology ENNReal
set_option maxHeartbeats 750000

variable {V : Type} {d : ℕ} {N : V → Fin d → V} {i : V} {T : SimpleGraph V}
   {σ : Measure (V → Bool)} {l : ℝ}


def spinFree (N : V → Fin d → V) (i : V) : Set (V → Bool) :=
  {x | x i = false ∧ ∀ j, x (N i j) = false}

def spinToggle (N : V → Fin d → V) (i : V) (x : V → Bool) :=
  Function.update x i (decide (x i = false ∧ ∀ j, x (N i j)=false))

theorem spinFree_measurable (N : V → Fin d → V) (i : V) : MeasurableSet (spinFree N i) := by
  simp only [spinFree,Set.setOf_and,Set.setOf_forall]
  exact ((measurable_pi_apply i) (measurableSet_singleton false)).inter
    (MeasurableSet.iInter fun j => (measurable_pi_apply (N i j)) (measurableSet_singleton false))

theorem spinToggle_measurable (N : V → Fin d → V) (i : V) : Measurable (spinToggle N i) := by
  apply measurable_pi_lambda
  intro v
  by_cases h : v=i
  · subst v
    have he : (fun x => spinToggle N i x i) =
        (fun x => if x ∈ spinFree N i then true else false) := by
      funext x
      by_cases h : x i = false ∧ ∀ j, x (N i j)=false <;> simp [spinToggle,spinFree,h]
    rw [he]
    exact Measurable.ite (spinFree_measurable _ _) measurable_const measurable_const
  simp only [spinToggle,Function.update_of_ne h]
  exact measurable_pi_apply _

private theorem gibbs_hit (hg : Gibbs N σ l) {S : Finset V} {g : (V → Bool) → ℝ}
    (h : Test S g) (x : ↑S → Bool) :
    (∫ s, hit x g s ∂σ) = ∫ s, spec N l S s x * g s ∂σ := by
  have hh := (hg S).2 (fun y => if y=x then 1 else 0) g h.1 h.2
  simpa [hit,mul_ite,ite_mul] using hh.symm

private theorem gibbs_delete (hg : Gibbs N σ l) (a : Forward N)
    {S : Finset V} {g : (V → Bool) → ℝ} (h : Test S g)
    {x : ↑S → Bool} {u : ↑S} (hu : x u = true) :
    (∫ s, hit x g s ∂σ) = l * ∫ s, hit (Band.clear x u) (mask N u x g) s ∂σ := by
  rw [gibbs_hit hg h,gibbs_hit hg (h.mask N u x),← integral_const_mul]
  apply integral_congr_ae
  apply Eventually.of_forall
  intro s
  change W N l S x s / _ * _ = l * (W N l S (Band.clear x u) s / _ * _)
  rw [W_clear a hu,mask]
  split <;> ring

private theorem read_one (v : V) (b : Bool) (s : V → Bool) :
    readSpin {v} s = (fun _ => b) ↔ s v = b := by
  refine ⟨fun h => congrFun h ⟨v,mem_singleton_self _⟩,fun h => ?_⟩
  funext j
  exact (congrArg s (mem_singleton.mp j.property)).trans h

private theorem force_one (v : V) (s : V → Bool) :
    plug {v} s (fun _ => true) = Function.update s v true := by
  funext j
  by_cases h : j=v
  · subst j; simp [plug]
  simp [plug,h]

variable [Countable V] [IsProbabilityMeasure σ]

theorem spinDB (hN : TreePorts T N) (hg : TreeGibbs T σ l) (hl : 0 < l) (i : V) :
    σ.restrict {x | x i = true} =
      ENNReal.ofReal l • (σ.restrict (spinFree N i)).map (spinToggle N i) := by
  ext A hA
  let S : Finset V := {i}
  let x : ↑S → Bool := fun _ => true
  let u : ↑S := ⟨i,mem_singleton_self _⟩
  let g := fun s : V → Bool => A.indicator (fun _ => (1:ℝ)) (plug S s x)
  have ht : Test S g := by
    have hp : Measurable[outside S] (fun s => plug S s x) := by
      letI := outside S
      exact measurable_pi_lambda _ (plug_measurable x)
    refine ⟨(measurable_const.indicator hA).comp hp,fun s => ?_⟩
    unfold g Set.indicator
    split <;> norm_num
  obtain ⟨a⟩ := hN.forward
  have he := gibbs_delete (hN.gibbs_iff.mp hg) a ht (x:=x) (u:=u) rfl
  have he₁ : hit x g = (A ∩ {s | s i = true}).indicator (1 : (V → Bool) → ℝ) := by
    funext s
    unfold hit
    have hr : readSpin S s = x ↔ s i = true := read_one i true s
    simp only [hr]
    by_cases hi : s i = true
    · have hf : plug S s x = s := (force_one i s).trans (by rw [← hi,Function.update_eq_self])
      simp [hi,g,hf,Set.indicator]
    simp [hi,Set.indicator]
  have hc : Band.clear x u = (fun _ => false) := by
    funext j
    have hj : j = u := Subtype.ext (mem_singleton.mp j.property)
    rw [hj,Band.clear,Function.update_self]
  have he₂ : hit (Band.clear x u) (mask N u x g) =
      (spinToggle N i ⁻¹' A ∩ spinFree N i).indicator (1 : (V → Bool) → ℝ) := by
    funext s
    have ha : available N u.val (plug S s x) ↔ available N i s := by
      unfold available
      rw [force_one i s]
      exact forall_congr' fun j => by rw [show u.val=i from rfl,
        Function.update_of_ne (hN.adj i j).ne.symm]
    have hr : readSpin S s = (fun _ => false) ↔ s i = false := read_one i false s
    simp only [hc,hit,hr,mask,ha]
    by_cases hf : s ∈ spinFree N i
    · have ht : spinToggle N i s = plug S s x := by
        rw [spinToggle,decide_eq_true (show s i = false ∧ ∀ j, s (N i j) = false from hf),force_one i s]
      simp [hf.1,hf,g,ht,Set.indicator,show available N i s from hf.2]
    rw [Set.indicator_of_not_mem (fun h => hf h.2)]
    split_ifs with h₁ h₂
    · exact (hf ⟨h₁,h₂⟩).elim
    all_goals rfl
  have hm : MeasurableSet {s : V → Bool | s i = true} := (show Measurable (fun s : V → Bool => s i) from measurable_pi_apply i) (measurableSet_singleton true)
  rw [he₁,he₂,integral_indicator_one (hA.inter hm),
    integral_indicator_one (((spinToggle_measurable N i) hA).inter (spinFree_measurable _ _))] at he
  rw [Measure.restrict_apply hA,Measure.smul_apply,Measure.map_apply (spinToggle_measurable _ _) hA,
    Measure.restrict_apply ((spinToggle_measurable N i) hA),smul_eq_mul]
  simpa only [measureReal_def,ENNReal.ofReal_mul hl.le,ENNReal.ofReal_toReal (measure_ne_top _ _)]
    using congrArg ENNReal.ofReal he

theorem spinSupport (hN : TreePorts T N) (hg : TreeGibbs T σ l) (hl : 0 < l) :
    ∀ᵐ x ∂σ, ∀ v, x v = true → ∀ i, x (N v i) = false := by
  apply ae_all_iff.mpr
  intro v
  have hm : MeasurableSet {s : V → Bool | s v = true} := (show Measurable (fun s : V → Bool => s v) from measurable_pi_apply v) (measurableSet_singleton true)
  change ∀ᵐ x ∂σ, x ∈ {s : V → Bool | s v = true} → ∀ i, x (N v i) = false
  rw [← ae_restrict_iff' hm,spinDB hN hg hl]
  apply Measure.ae_smul_measure
  rw [ae_map_iff (spinToggle_measurable N v).aemeasurable]
  · filter_upwards [ae_restrict_mem (spinFree_measurable N v)] with x hx i
    rw [spinToggle,Function.update_of_ne (hN.adj v i).ne.symm]
    exact hx.2 _
  simp only [Set.setOf_forall]
  exact MeasurableSet.iInter fun i => (show Measurable (fun s : V → Bool => s (N v i)) from measurable_pi_apply _) (measurableSet_singleton false)

end
end Transition.Table


#print axioms Transition.Table.spinDB
#print axioms Transition.Table.spinSupport
