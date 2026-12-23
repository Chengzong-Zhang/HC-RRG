import Transition.RateThreshold

namespace Transition.Band
noncomputable section
open P8Hardcore Real Finset Filter Classical MeasureTheory
open scoped Topology
variable {d : ℕ} {τ : ℝ}

def StarUnit (x : Star d) := (0 ≤ x.1 ∧ x.1 ≤ 1) ∧ ∀ j, 0 ≤ x.2 j ∧ x.2 j ≤ 1

theorem treeRow_box (τ : ℝ) {x : Star d} (hx : StarUnit x) :
    treeRow τ x ∈ Set.Icc (0 : Row) (1,1,d,d,1) := by
  have h₀ {a : ℝ} (ha : 0 ≤ a ∧ a ≤ 1) :
      (0 ≤ upper τ a ∧ upper τ a ≤ 1) ∧ (0 ≤ lower τ a ∧ lower τ a ≤ 1) := by
    unfold upper lower
    split <;> simp [ha.1,ha.2]
  have hb (w : Fin d → ℝ) (hw : ∀ j, 0 ≤ w j ∧ w j ≤ 1) :
      0 ≤ ∑ j, w j ∧ (∑ j, w j) ≤ d := by
    refine ⟨sum_nonneg (fun j _ => (hw j).1),?_⟩
    simpa using sum_le_sum (s:=univ) (fun j _ => (hw j).2)
  have hu := hb _ (fun j => (h₀ (hx.2 j)).1)
  have hl := hb _ (fun j => (h₀ (hx.2 j)).2)
  have hm : 0 ≤ (treeRow τ x).2.2.2.2 ∧ (treeRow τ x).2.2.2.2 ≤ 1 := by
    simp only [treeRow]
    have h (j : Fin d) : 0 ≤ 1-upper τ (x.2 j) := sub_nonneg.mpr (h₀ (hx.2 j)).1.2
    split
    · exact ⟨le_rfl,zero_le_one⟩
    · exact ⟨prod_nonneg (fun j _ => h j),
        prod_le_one (fun j _ => h j) (fun j _ => sub_le_self _ (h₀ (hx.2 j)).1.1)⟩
  exact ⟨⟨(h₀ hx.1).1.1,(h₀ hx.1).2.1,hu.1,hl.1,hm.1⟩,
    ⟨(h₀ hx.1).1.2,(h₀ hx.1).2.2,hu.2,hl.2,hm.2⟩⟩

theorem row_bound (d : ℕ) (F : Row → ℝ) (hF : Continuous F) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ τ : ℝ, ∀ x : Star d, StarUnit x → |F (treeRow τ x)| ≤ C := by
  obtain ⟨C,hC⟩ := (isCompact_Icc (a:=(0:Row)) (b:=(1,1,d,d,1))).exists_bound_of_continuousOn
    hF.continuousOn
  refine ⟨max C 0,le_max_right _ _,?_⟩
  intro τ x hx
  rw [← Real.norm_eq_abs]
  exact (hC _ (treeRow_box τ hx)).trans (le_max_left _ _)

theorem row_dominated {Ω : Type} [MeasurableSpace Ω] (ν : Measure Ω) [IsProbabilityMeasure ν]
    (X : ℕ → Ω → Star d) (x : Ω → Star d) (hx : Measurable x)
    (hX : ∀ k, Measurable (X k)) (hu : ∀ k ω, StarUnit (X k ω))
    (ha : ∀ᵐ ω ∂ν, Tendsto (fun k => X k ω) atTop (𝓝 (x ω)))
    (ht : ∀ᵐ z ∂ν.map x, Nonatom τ z)
    (F : Row → ℝ) (hf : Continuous F) :
    Tendsto (fun k => ∫ ω, F (treeRow τ (X k ω)) ∂ν)
      atTop (𝓝 (∫ y, F (treeRow τ y) ∂ν.map x)) := by
  obtain ⟨C,_,hC⟩ := row_bound d F hf
  have hm : Measurable (fun y : Star d => F (treeRow τ y)) :=
    hf.measurable.comp (treeRow_measurable τ)
  rw [integral_map hx.aemeasurable hm.aestronglyMeasurable]
  refine tendsto_integral_of_dominated_convergence (fun _ => C)
    (fun k => (hm.comp (hX k)).aestronglyMeasurable) (integrable_const _) ?_ ?_
  · intro k
    exact Eventually.of_forall (fun ω => by rw [Real.norm_eq_abs]; exact hC τ _ (hu k ω))
  · filter_upwards [ha,ae_of_ae_map hx.aemeasurable ht] with ω ha' ht'
    exact (hf.tendsto _).comp (treeRow_tendsto ha' ht')

end
end Transition.Band
#print axioms Transition.Band.row_dominated
