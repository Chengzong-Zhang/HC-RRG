import Transition.RateDominated
import Transition.RateDiagonal
import Transition.RateBand

namespace Transition.Band
noncomputable section
open P8Hardcore Real Finset Filter Classical MeasureTheory
open scoped Topology
variable {d : ℕ} {τ : ℝ} {A : ℕ → Type} [∀ k, Fintype (A k)]
  {n : ℕ → ℕ} {G : ∀ k, Graph (n k)}
  {Ω : Type} [MeasurableSpace Ω] {ν : Measure Ω} [IsProbabilityMeasure ν]

/-- At each radius, only its finite cylinder frequencies need to converge.
The choice of graph subsequence is independent of every continuous test. -/
theorem diagonal_approx
    (P : ∀ k : ℕ, ∀ r, A r → ℝ)
    (a : ∀ r, Ω → A r) (ha : ∀ r i, MeasurableSet {ω | a r ω = i})
    (hP : ∀ r, Tendsto (fun k => P k r) atTop (𝓝 (fun i => (ν {ω | a r ω = i}).toReal)))
    (f : ∀ r, A r → Star d) (hf : ∀ r i, StarUnit (f r i))
    (x : Ω → Star d) (hx : Measurable x)
    (hlim : ∀ᵐ ω ∂ν, Tendsto (fun r => f r (a r ω)) atTop (𝓝 (x ω)))
    (ht : ∀ᵐ z ∂ν.map x, Nonatom τ z)
    (p : ∀ k : ℕ, ℕ → Fin (n k) → ℝ)
    (hp : ∀ k r (F : Row → ℝ),
      mean (P k r) (F ∘ treeRow τ ∘ f r) = rateAvg (F ∘ graphRow (G k) τ (p k r))) :
    ∃ φ : ℕ → ℕ, Tendsto φ atTop atTop ∧
      Approx (n:=n ∘ φ) (fun k => G (φ k)) (fun k => p (φ k) k) τ (ν.map x) := by
  obtain ⟨φ,hφ,hdiag⟩ := diagonal_frequency hP
  refine ⟨φ,hφ,?_⟩
  intro F hF
  let X := fun r ω => f r (a r ω)
  have hX (r : ℕ) : Measurable (X r) := by
    intro s _
    have he : X r ⁻¹' s = ⋃ i, if f r i ∈ s then {ω | a r ω = i} else ∅ := by
      ext ω
      rw [Set.mem_preimage,Set.mem_iUnion]
      constructor
      · intro h
        exact ⟨a r ω,by rw [if_pos (show f r (a r ω) ∈ s from h)]; exact rfl⟩
      · rintro ⟨i,hi⟩
        split at hi
        · change a r ω = i at hi
          subst i
          assumption
        · exact False.elim hi
    rw [he]
    apply MeasurableSet.iUnion
    intro i
    split
    · exact ha r i
    · exact MeasurableSet.empty
  have hd := row_dominated ν X x hx hX (fun r ω => hf r (a r ω)) hlim ht F hF
  obtain ⟨C,hC,hb⟩ := row_bound d F hF
  have hh := hdiag (fun r => F ∘ treeRow τ ∘ f r) C hC (fun r i => hb τ _ (hf r i))
  have hu := hh.add hd
  rw [zero_add] at hu
  apply hu.congr
  intro k
  rw [hp,finite_integral ν (a k) (ha k)]
  exact sub_add_cancel _ _

end
end Transition.Band
#print axioms Transition.Band.diagonal_approx
