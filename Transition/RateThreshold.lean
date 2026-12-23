import Transition.RateBandLocal
import Mathlib.Topology.Algebra.Module.Cardinality
import Mathlib.MeasureTheory.Integral.DominatedConvergence

namespace Transition.Band
noncomputable section
open P8Hardcore Real Finset Filter Classical MeasureTheory
open scoped Topology
variable {d : ℕ} {τ : ℝ}

def Nonatom (τ : ℝ) (x : Star d) := x.1 ≠ τ ∧ ∀ j, x.2 j ≠ τ

theorem choose_threshold (μ : Measure (Star d)) [IsProbabilityMeasure μ]
    (hL : 0 < L d) :
    ∃ τ : ℝ, 1/(2*L d^10) ≤ τ ∧ τ ≤ 1/L d^10 ∧ ∀ᵐ x ∂μ, Nonatom τ x := by
  let bad := fun f : Star d → ℝ => {t : ℝ | 0 < μ {x | f x = t}}
  let E := bad Prod.fst ∪ ⋃ j, bad (fun x => x.2 j)
  have he : E.Countable := by
    apply Set.Countable.union (Measure.countable_meas_level_set_pos (μ:=μ) measurable_fst)
    apply Set.countable_iUnion
    intro j
    exact Measure.countable_meas_level_set_pos (μ:=μ)
      ((measurable_pi_apply j).comp measurable_snd)
  have hh : 1/(2*L d^10) < 1/L d^10 := one_div_lt_one_div_of_lt (by positivity)
    (by linarith [pow_pos hL 10])
  obtain ⟨t,ht,ht'⟩ := (he.dense_compl ℝ).inter_open_nonempty _
    isOpen_Ioo (Set.nonempty_Ioo.mpr hh)
  have h : t ∉ E := ht'
  have h₀ : ∀ᵐ x ∂μ, x.1 ≠ t := by
    apply ae_iff.mpr
    simp only [ne_eq,not_not]
    exact nonpos_iff_eq_zero.mp (not_lt.mp (fun hn => h (Or.inl hn)))
  have h₁ : ∀ᵐ x ∂μ, ∀ j, x.2 j ≠ t := by
    apply ae_all_iff.mpr
    intro j
    apply ae_iff.mpr
    simp only [ne_eq,not_not]
    exact nonpos_iff_eq_zero.mp (not_lt.mp (fun hn => h (Or.inr (Set.mem_iUnion.mpr ⟨j,hn⟩))))
  exact ⟨t,ht.1.le,ht.2.le,h₀.and h₁⟩

theorem threshold_tendsto {x : ℕ → ℝ} {a : ℝ} (hx : Tendsto x atTop (𝓝 a)) (ha : a ≠ τ) :
    Tendsto (fun k => upper τ (x k)) atTop (𝓝 (upper τ a)) ∧
    Tendsto (fun k => lower τ (x k)) atTop (𝓝 (lower τ a)) := by
  rcases lt_or_gt_of_ne ha with h|h
  · have he := hx.eventually (gt_mem_nhds h)
    simp only [upper,lower,if_neg (not_lt.mpr h.le)]
    exact ⟨tendsto_const_nhds.congr' (he.mono fun _ hk =>
      (if_neg (not_lt.mpr (le_of_lt hk))).symm), hx.congr'
      (he.mono fun _ hk => (if_neg (not_lt.mpr (le_of_lt hk))).symm)⟩
  · have he := hx.eventually (lt_mem_nhds h)
    simp only [upper,lower,if_pos h]
    exact ⟨hx.congr' (he.mono fun _ hk => (if_pos hk).symm),
      tendsto_const_nhds.congr' (he.mono fun _ hk => (if_pos hk).symm)⟩

theorem treeRow_tendsto {x : ℕ → Star d} {a : Star d}
    (hx : Tendsto x atTop (𝓝 a)) (ha : Nonatom τ a) :
    Tendsto (fun k => treeRow τ (x k)) atTop (𝓝 (treeRow τ a)) := by
  have h₀ := threshold_tendsto hx.fst_nhds ha.1
  have h₁ (j : Fin d) := threshold_tendsto (tendsto_pi_nhds.mp hx.snd_nhds j) (ha.2 j)
  have hu := tendsto_finset_sum univ (fun j _ => (h₁ j).1)
  have hl := tendsto_finset_sum univ (fun j _ => (h₁ j).2)
  have hp := tendsto_finset_prod univ (fun j _ => (tendsto_const_nhds (x:=(1:ℝ))).sub (h₁ j).1)
  unfold treeRow
  refine h₀.1.prodMk_nhds (h₀.2.prodMk_nhds (hu.prodMk_nhds (hl.prodMk_nhds ?_)))
  rcases lt_or_gt_of_ne ha.1 with h|h
  · rw [if_neg (not_lt.mpr h.le)]
    exact hp.congr' ((hx.fst_nhds.eventually (gt_mem_nhds h)).mono
      (fun _ hk => (if_neg (not_lt.mpr (le_of_lt hk))).symm))
  · rw [if_pos h]
    exact tendsto_const_nhds.congr' ((hx.fst_nhds.eventually (lt_mem_nhds h)).mono
      (fun _ hk => (if_pos hk).symm))

theorem treeRow_measurable (τ : ℝ) : Measurable (treeRow (d:=d) τ) := by
  have hu : Measurable (upper τ) := Measurable.ite (measurableSet_lt measurable_const measurable_id)
    measurable_id measurable_const
  have hl : Measurable (lower τ) := Measurable.ite (measurableSet_lt measurable_const measurable_id)
    measurable_const measurable_id
  unfold treeRow
  apply Measurable.prodMk (hu.comp measurable_fst)
  apply Measurable.prodMk (hl.comp measurable_fst)
  apply Measurable.prodMk (Finset.measurable_sum _ (fun j _ =>
    hu.comp ((measurable_pi_apply j).comp measurable_snd)))
  apply Measurable.prodMk (Finset.measurable_sum _ (fun j _ =>
    hl.comp ((measurable_pi_apply j).comp measurable_snd)))
  exact Measurable.ite (measurableSet_lt measurable_const measurable_fst) measurable_const
    (Finset.measurable_prod _ (fun j _ => measurable_const.sub
      (hu.comp ((measurable_pi_apply j).comp measurable_snd))))

end
end Transition.Band
#print axioms Transition.Band.treeRow_tendsto
#print axioms Transition.Band.choose_threshold
