import Transition.GeometryVacancyFieldStarCover
namespace Transition.Field
noncomputable section
open Real P8Hardcore Finset Classical Filter Vacancy
variable {C l β : ℝ} {n d : ℕ} {G : Graph n} {H : Finset (Fin n)} {p : Fin n → ℝ}

open Band MeasureTheory
open scoped Topology
variable {q : ℝ} {V : Type} {N : V → Fin d → V} {v : V}
variable {ν : Measure (V → Bool)} [IsProbabilityMeasure ν]
  {m : ℕ → ℕ} {F : ∀ k, Graph (m k)} {s : ∀ k, Fin (m k) → Bool}
  {c : ∀ k, RandomCover N v (F k) (s k)}
  {x : (V → Bool) → Star d} {R : ℕ → ℕ}

def PairLimit (F : ∀ k, Graph (m k)) (p : ∀ k, Fin (m k) → ℝ)
    (l q : ℝ) (ν : Measure (V → Bool)) (x : (V → Bool) → Star d) : Prop :=
  ∀ f : ℝ × ℝ → ℝ, Continuous f →
    Tendsto (fun k => rateAvg (f ∘ graphPair (F k) l q (p k))) atTop
      (𝓝 (∫ ω, f (0,(x ω).1) ∂ν))

theorem pair_limit (a : Anchor d l q) (rev : ∀ i j, ∃ k, N (N i j) k = i)
    (ha : CoverLimit N v c ν id)
    (ht : ∀ᵐ ω ∂ν, Tendsto (fun k => msgStar N v ω l (R k)) atTop (𝓝 (x ω)))
    (h : ∀ᵐ ω ∂ν, Aligned l (x ω)) :
    ∃ φ : ℕ → ℕ, Tendsto φ atTop atTop ∧
      PairLimit (m:=m ∘ φ) (fun k => F (φ k))
      (fun k => fieldMsg (F (φ k)) (s (φ k)) l (R k)) l q ν x := by
  let S := fun k => supportStar N v (R k)
  let P := fun i k => (c i).freq (S k)
  let A := fun k ω => readSpin (S k) ω
  have hp : ∀ k, Tendsto (fun i => P i k) atTop (𝓝 (fun y => (ν {ω | A k ω = y}).toReal)) :=
    fun k => ha.converges _
  obtain ⟨φ,hφ,hdiag⟩ := diagonal_frequency hp
  refine ⟨φ,hφ,?_⟩
  intro f hf
  let g := fun k => f ∘ starPair l q ∘ starFrom N v l (R k)
  obtain ⟨C,hC⟩ := (isCompact_Icc (a:=(0:ℝ × ℝ)) (b:=1)).exists_bound_of_continuousOn
    hf.continuousOn
  have hb (k) (i) : |g k i| ≤ max C 0 := by
    rw [← Real.norm_eq_abs]
    exact (hC _ (star_range a (star_unit a.hl.le _ _ _ _))).trans (le_max_left _ _)
  have hm (k) : Measurable (fun ω => g k (A k ω)) := by
    intro u _
    have he : (fun ω => g k (A k ω)) ⁻¹' u =
        ⋃ i, if g k i ∈ u then {ω | A k ω = i} else ∅ := by
      ext ω
      rw [Set.mem_preimage,Set.mem_iUnion]
      constructor
      · intro hω
        exact ⟨A k ω,by rw [if_pos (show g k (A k ω) ∈ u from hω)]; exact rfl⟩
      · rintro ⟨i,hi⟩
        split at hi
        · change A k ω = i at hi
          subst i
          assumption
        · exact False.elim hi
    rw [he]
    apply MeasurableSet.iUnion
    intro i
    split
    · exact ha.measurable (S k) i
    · exact MeasurableSet.empty
  have hd : Tendsto (fun k => ∫ ω, g k (A k ω) ∂ν) atTop
      (𝓝 (∫ ω, f (0,(x ω).1) ∂ν)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => max C 0)
      (fun k => (hm k).aestronglyMeasurable) (integrable_const _) ?_ ?_
    · intro k
      exact Eventually.of_forall fun ω => by rw [Real.norm_eq_abs]; exact hb k _
    · filter_upwards [ht,h] with ω hω hω'
      simp only [g,A,S,Function.comp_apply,star_read]
      exact (hf.tendsto _).comp (star_converges a hω hω')
  have hu := (hdiag g (max C 0) (le_max_right _ _) hb).add hd
  rw [zero_add] at hu
  apply hu.congr
  intro k
  rw [finite_integral ν (A k) (ha.measurable (S k)),sub_add_cancel]
  exact pair_mean (c (φ k)) rev l q (R k) f

end
end Transition.Field
#print axioms Transition.Field.pair_limit
