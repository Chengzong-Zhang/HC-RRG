import Transition.SmallActivityBridgeClear
namespace Transition.Table
noncomputable section
open Classical P8Hardcore Finset Filter
open scoped Topology
set_option maxHeartbeats 1000000
variable {V : Type} {B : ℝ}
open Spread Local Band Empirical MeasureTheory BranchPosterior SimpleGraph
variable {d : ℕ} {N : V → Fin d → V} {o : V} {T : SimpleGraph V}
  {a : Forward N} {ν : Measure (Record V)} {μ : Measure (V → Bool)} {l p q : ℝ}
open BranchFiltration
variable {v : V} {i : Fin d}
open BranchHeap
open scoped ENNReal InnerProductSpace
variable {D U : Set V} {f g : Record V → ℝ} {A : Set (Record V)}

variable [Countable V] [IsProbabilityMeasure ν]

theorem proj_right (hf : MemLp f 2 ν) (hg : MemLp g 2 ν) (hm : Measurable f)
    (hi : FixedOn ν D f) :
    (∫ t, f t * proj ν D g t ∂ν) = ∫ t, f t * g t ∂ν := by
  simpa only [mul_comm] using proj_inner hg hf hm hi

theorem integral_extend (ha : MeasurableSet A) (he : ∀ᵐ t ∂ν, t ∈ A → f t = g t)
    (hg : ∀ᵐ t ∂ν, t ∉ A → g t = 0) :
    (∫ t in A, f t ∂ν) = ∫ t, g t ∂ν := by
  rw [← integral_indicator ha]
  apply integral_congr_ae
  filter_upwards [he,hg] with t h h'
  by_cases ht : t ∈ A
  · rw [Set.indicator_of_mem ht,h ht]
  rw [Set.indicator_of_not_mem ht,h' ht]

namespace Mixing
variable (h : Mixing T N a ν l p q)
include h
theorem double_product (v : V) (i j : Fin d) (hr : N (N v i) j = v)
    (hv : MemLp (mark v) 2 ν) (hw : MemLp (mark (N v i)) 2 ν) :
    (density d l q / (1-q)^(d-1)) * (∫ t,
      proj ν (Frond a v i) (mark v) t * proj ν (Frond a (N v i) j) (mark (N v i)) t ∂ν) =
      ∫ t, proj ν Set.univ (mark v) t * proj ν Set.univ (mark (N v i)) t ∂ν := by
  let F := Frond a v i
  let G := Frond a (N v i) j
  let A := proj ν F (mark v)
  let Y := proj ν Set.univ (mark (N v i))
  let C := proj ν G A
  let J : Finset V := {v,N v i}
  let g := C ∘ clear J
  have hs := treeShape_of_isAcyclic h.markov.ports a h.markov.tree.2
  have ha := proj_mem hv F
  have hc := proj_mem ha G
  have hy := proj_mem hw Set.univ
  have hcf : FixedOn ν F C := by
    intro w hw
    exact h.rev.proj_fixed_across h.markov.ports ha proj_measurable (proj_fixed _ F _ w hw)
      (fun _ hz => sides_far h.markov.tree h.markov.ports a hr hz hw)
  have hcg := proj_fixed ν G A
  have hi (z : V) (hz : z ∉ J) : ∀ᵐ t ∂ν, C (shift z t) = C t := by
    simp only [J,mem_insert,mem_singleton,not_or] at hz
    exact (split_sides h.markov.tree h.markov.ports a hr hz.1 hz.2).elim (hcf z) (hcg z)
  obtain ⟨hgi,hge⟩ := clear_invariant h.rev J hi
  have hge' : ∀ᵐ t ∂ν, t ∈ emptyPair v (N v i) → g t = C t := by
    filter_upwards [hge] with t ht he
    exact ht (by simp [J];exact he)
  have hg := clear_mem h.rev hc proj_measurable J
  have hgm : Measurable g := proj_measurable.comp (clear_measurable J)
  have hcs : ∀ᵐ t ∂ν, t ∉ emptyPair v (N v i) → C t = 0 := by
    have hst : Stable ν G (emptyPair v (N v i)) := by
      refine (stable_bit h.rev ?_ _).inter (stable_bit h.rev (fun h => (frond_far hs h).1 rfl) _)
      intro h'
      exact (frond_far hs h').2 j hr.symm
    apply proj_support (ha.integrable one_le_two) hst
    have h' := proj_support (hv.integrable one_le_two)
      (stable_free h.rev (D:=F) (fun _ h => frond_far hs h)) (mark_support h.rev v)
    exact h'.mono fun t ht he => ht (fun hm => he ⟨hm.1,hm.2 i⟩)
  have he : (∫ t, C t * mark (N v i) t ∂ν) = ∫ t, g t * mark (N v i) t ∂ν := by
    apply integral_congr_ae
    filter_upwards [hge',mark_support h.rev (N v i)] with t ht ht'
    by_cases hm : t ∈ freeSet N (N v i)
    · rw [ht ⟨by simpa only [hr] using hm.2 j,hm.1⟩]
    rw [ht' hm,mul_zero,mul_zero]
  have hys : FixedOn ν Set.univ Y := proj_fixed _ _ _
  have h₁ := integral_scaling (hgm.mul (show Measurable Y from proj_measurable))
    (show FixedOn ν Set.univ (fun t => g t * Y t) from fun z hz => by
      filter_upwards [hgi z hz,hys z hz] with t ht ht';exact congrArg₂ (· * ·) ht ht')
    (emptyPair_measurable v (N v i)) MeasurableSet.univ
    (div_nonneg h.density_pos.le (pow_nonneg (sub_nonneg.mpr h.markov.lt.le) _))
    (fun S hS => by rw [Set.inter_univ];exact h.empty_mass v i S hS)
  rw [setIntegral_univ] at h₁
  have h₂ : (∫ t in emptyPair v (N v i), g t * Y t ∂ν) = ∫ t, C t * Y t ∂ν := by
    apply integral_extend (emptyPair_measurable _ _)
    · exact hge'.mono fun t ht he => congrArg (· * Y t) (ht he)
    exact hcs.mono fun t ht he => by rw [ht he,zero_mul]
  have hy' (D : Set V) : FixedOn ν D Y := fun z _ => hys z (Set.mem_univ _)
  rw [← proj_inner ha (proj_mem hw G) proj_measurable (proj_fixed _ G _),
    proj_right hc hw proj_measurable hcg,he,← proj_right hg hw hgm hgi,← h₁,h₂,
    proj_inner ha hy proj_measurable (hy' G),proj_inner hv hy proj_measurable (hy' F),
    proj_inner hv hy proj_measurable hys]
end Mixing
end
end Transition.Table
#print axioms Transition.Table.Mixing.double_product
