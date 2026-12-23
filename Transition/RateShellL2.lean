import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Tactic.Linarith

namespace Transition.Band
noncomputable section
open Filter Classical MeasureTheory
open scoped Topology InnerProductSpace
variable {Ω I : Type} [MeasurableSpace Ω] {ν : Measure Ω}

/-- Nested conditional projections are Cauchy in the Hilbert norm, even
without identifying the limit with a completed tail sigma field. -/
theorem shell_cauchy {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (f : ℕ → E) (hp : ∀ r s, r ≤ s → ⟪f r,f s⟫_ℝ = ⟪f s,f s⟫_ℝ) :
    CauchySeq f := by
  have hd (r s : ℕ) (h : r ≤ s) :
      dist (f r) (f s)^2 = ‖f r‖^2-‖f s‖^2 := by
    rw [dist_eq_norm,norm_sub_sq_real,hp r s h,real_inner_self_eq_norm_sq]
    ring
  have hmono : Antitone (fun r => ‖f r‖^2) := by
    intro r s h
    exact sub_nonneg.mp ((hd r s h) ▸ sq_nonneg (dist (f r) (f s)))
  have hl := tendsto_atTop_ciInf hmono
    (show BddBelow (Set.range (fun r => ‖f r‖^2)) from
      ⟨0,by rintro _ ⟨r,rfl⟩; exact sq_nonneg _⟩)
  apply Metric.cauchySeq_iff.mpr
  intro ε hε
  obtain ⟨k,hk⟩ := Metric.cauchySeq_iff.mp hl.cauchySeq (ε^2) (sq_pos_of_pos hε)
  refine ⟨k,?_⟩
  intro r hr s hs
  have hh := hk r hr s hs
  rw [Real.dist_eq] at hh
  have he : dist (f r) (f s)^2 = |‖f r‖^2-‖f s‖^2| := by
    rcases le_total r s with h|h
    · rw [hd r s h,abs_of_nonneg (sub_nonneg.mpr (hmono h))]
    · rw [dist_comm,hd s r h,abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr (hmono h))]
  exact lt_of_pow_lt_pow_left₀ 2 hε.le (he.trans_lt hh)

theorem shell_in_measure (f : ℕ → Ω → ℝ) (hf : ∀ r, MemLp (f r) 2 ν)
    (hp : ∀ r s, r ≤ s → (∫ ω, f r ω*f s ω ∂ν) = ∫ ω, f s ω*f s ω ∂ν) :
    ∃ g : Ω → ℝ, Measurable g ∧ TendstoInMeasure ν f atTop g := by
  let u := fun r => (hf r).toLp (f r)
  have hu (r s : ℕ) : ⟪u r,u s⟫_ℝ = ∫ ω, f r ω*f s ω ∂ν := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [(hf r).coeFn_toLp,(hf s).coeFn_toLp] with ω hr hs
    unfold u
    rw [hr,hs,RCLike.inner_apply']
    rfl
  obtain ⟨g,hg⟩ := cauchySeq_tendsto_of_complete
    (shell_cauchy u (fun r s h => by rw [hu,hu,hp r s h]))
  refine ⟨g,(Lp.stronglyMeasurable g).measurable,?_⟩
  exact (tendstoInMeasure_of_tendsto_Lp hg).congr (fun r => (hf r).coeFn_toLp) EventuallyEq.rfl

theorem common_subsequence [Fintype I] {f : I → ℕ → Ω → ℝ} {g : I → Ω → ℝ}
    (h : ∀ i, TendstoInMeasure ν (f i) atTop (g i)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧
      ∀ᵐ ω ∂ν, ∀ i, Tendsto (fun k => f i (φ k) ω) atTop (𝓝 (g i ω)) := by
  have aux (s : Finset I) : ∃ φ : ℕ → ℕ, StrictMono φ ∧
      ∀ᵐ ω ∂ν, ∀ i ∈ s, Tendsto (fun k => f i (φ k) ω) atTop (𝓝 (g i ω)) := by
    induction s using Finset.induction_on with
    | empty => exact ⟨id,strictMono_id,Eventually.of_forall (by simp)⟩
    | @insert i s _ ih =>
      obtain ⟨φ,hφ,h₁⟩ := ih
      obtain ⟨ψ,hψ,h₂⟩ := ((h i).comp hφ.tendsto_atTop).exists_seq_tendsto_ae
      refine ⟨φ ∘ ψ,hφ.comp hψ,?_⟩
      filter_upwards [h₁,h₂] with ω hw hw'
      intro j hj
      rcases Finset.mem_insert.mp hj with rfl|hj
      · exact hw'
      · exact (hw j hj).comp hψ.tendsto_atTop
  obtain ⟨φ,hφ,h₁⟩ := aux Finset.univ
  exact ⟨φ,hφ,h₁.mono (fun _ hw i => hw i (Finset.mem_univ _))⟩

end
end Transition.Band
#print axioms Transition.Band.shell_in_measure
#print axioms Transition.Band.common_subsequence
