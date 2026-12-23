import Transition.RateGibbsBand

namespace Transition.Band
noncomputable section
open Finset Classical MeasureTheory
variable {V : Type} {d : ℕ} {N : V → Fin d → V} {l : ℝ}
  {ν : Measure (V → Bool)} {S : Finset V} {g : (V → Bool) → ℝ}

def available (N : V → Fin d → V) (i : V) (s : V → Bool) :=
  ∀ j, s (N i j) = false

def resample (N : V → Fin d → V) (l : ℝ) (i : V) (f : (V → Bool) → ℝ) (s : V → Bool) :=
  (1-l/(1+l))*f (Function.update s i false) +
    l/(1+l)*f (Function.update s i (decide (available N i s)))

def SingleSite (N : V → Fin d → V) (ν : Measure (V → Bool)) (l : ℝ) :=
  ∀ (i : V) (f : (V → Bool) → ℝ), Measurable f → (∀ s, 0 ≤ f s ∧ f s ≤ 1) →
    (∫ s, f s ∂ν) = ∫ s, resample N l i f s ∂ν

theorem exterior_eq (hg : Measurable[outside S] g) {s t : V → Bool}
    (h : ∀ i ∉ S, s i = t i) : g s = g t := by
  let f := fun x : V → Bool => fun i : {j // j ∉ S} => x i.val
  have he : f s = f t := funext fun i => h _ i.property
  have hm : outside S ≤ MeasurableSpace.comap f inferInstance := by
    refine iSup_le (fun i => iSup_le (fun hi => ?_))
    have hp : Measurable (fun y : {j // j ∉ S} → Bool => y ⟨i,hi⟩) := measurable_pi_apply _
    have hc := MeasurableSpace.comap_mono (g:=f) hp.comap_le
    rw [MeasurableSpace.comap_comp] at hc
    exact hc
  obtain ⟨E,_,hE⟩ := MeasurableSpace.measurableSet_comap.mp
    (hm _ (hg (measurableSet_singleton (g t))))
  change s ∈ g ⁻¹' {g t}
  rw [← hE,Set.mem_preimage,he,← Set.mem_preimage,hE]
  exact rfl

theorem plug_measurable (x : ↑S → Bool) (i : V) :
    Measurable[outside S] (fun s => plug S s x i) := by
  by_cases hi : i ∈ S
  · simp only [plug,dif_pos hi]; exact measurable_const
  · simp only [plug,dif_neg hi]
    exact Measurable.of_comap_le (le_iSup_of_le i (le_iSup_of_le hi le_rfl))

def W (N : V → Fin d → V) (l : ℝ) (S : Finset V) (x : ↑S → Bool) (s : V → Bool) :=
  legalWeight N l S (plug S s x)

def empty (S : Finset V) : ↑S → Bool := fun _ => false

theorem W_empty (N : V → Fin d → V) (l : ℝ) (S : Finset V) (s : V → Bool) :
    W N l S (empty S) s = 1 := by
  rw [W,legal_factor]
  apply prod_eq_one
  intro i hi
  simp [factor,plug,hi,empty,compatible]

theorem W_nonneg (hl : 0 ≤ l) (x : ↑S → Bool) (s : V → Bool) : 0 ≤ W N l S x s := by
  unfold W legalWeight
  split <;> positivity

theorem W_measurable (N : V → Fin d → V) (l : ℝ) (x : ↑S → Bool) :
    Measurable[outside S] (W N l S x) := by
  have hp := plug_measurable x
  letI := outside S
  unfold W
  simp_rw [legal_factor]
  refine Finset.measurable_prod _ (fun v _ => ?_)
  unfold factor
  refine Measurable.mul ((measurable_of_countable (fun b : Bool => if b then l else 1)).comp
    (hp v)) (Finset.measurable_prod _ (fun i _ => ?_))
  exact (measurable_of_countable (fun z : Bool × Bool => compatible z.1 z.2)).comp
    ((hp v).prodMk (hp (N v i)))

theorem spec_measurable (N : V → Fin d → V) (l : ℝ) (x : ↑S → Bool) :
    Measurable[outside S] (fun s => spec N l S s x) := by
  letI := outside S
  exact (W_measurable N l x).div (Finset.measurable_sum _ (fun y _ => W_measurable N l y))

theorem W_total (hl : 0 ≤ l) (N : V → Fin d → V) (S : Finset V) (s : V → Bool) :
    0 < ∑ y, W N l S y s := by
  refine lt_of_lt_of_le ?_ (single_le_sum (f:=fun y => W N l S y s)
    (fun y _ => W_nonneg hl y s) (mem_univ (empty S)))
  change 0 < W N l S (empty S) s
  rw [W_empty]; norm_num

theorem spec_range (hl : 0 ≤ l) (N : V → Fin d → V) (x : ↑S → Bool) (s : V → Bool) :
    0 ≤ spec N l S s x ∧ spec N l S s x ≤ 1 := by
  have ht := W_total hl N S s
  exact ⟨div_nonneg (W_nonneg hl x s) ht.le,(div_le_one ht).mpr
    (single_le_sum (fun y _ => W_nonneg hl y s) (mem_univ x))⟩

end
end Transition.Band
#print axioms Transition.Band.spec_measurable
#print axioms Transition.Band.exterior_eq
