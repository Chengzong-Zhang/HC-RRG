import Transition.GeometryVacancyFieldCoarse
import Transition.GeometryVacancyFieldMarkovRaw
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
variable {w : V} {b : Forward N} {hl : 0 ≤ l} {φ : ℕ → ℕ}

/-- R2 coarse rigidity and profile with explicit finite-cylinder convergence,
both entries of the conditional transition kernel, and no logarithmic BP
condition in the definition of the homogeneous law. -/
theorem coarse_rigidity_semantic_proved :
    ∃ z : ℝ, 0 < z ∧ ∃ D : ℕ, ∀ d ≥ D, 0 < d ∧
    ((∃! t, Scale d t) ∧ ∀ t, Scale d t → ∃! b₁, Turn d t b₁) ∧
    (∀ ε : ℝ, 0 < ε → ∃ n₀ : ℕ, ∀ m ≥ n₀, Even (m*d) → d < m →
      let Ω := {H : SimpleGraph (Fin m) // ∀ v, (H.neighborSet v).ncard = d}
      0 < Fintype.card Ω ∧
        1-ε ≤ ((univ.filter (fun H : Ω => FieldEvent d m H.val)).card:ℝ)/Fintype.card Ω) ∧
    ∀ (V : Type) (N : V → Fin d → V) (v : V) (b : Forward N), TreeShape b →
    ∀ (m : ℕ → ℕ) (F : ∀ k, SimpleGraph (Fin (m k))),
    (∀ᶠ k in atTop, FieldEvent d (m k) (F k)) →
    ∀ (s : ∀ k, Fin (m k) → Bool) (c : ∀ k, RandomCover N v (F k) (s k))
      (ν : Measure (V → Bool)), IsProbabilityMeasure ν →
      (∀ S : Finset V, Tendsto (fun k => (c k).freq S) atTop
        (𝓝 (fun y => (ν {ω | ∀ i : ↑S, ω i = y i}).toReal))) →
    ∀ t, Scale d t → ∀ l : ℝ, 1/(2*(d:ℝ)) ≤ l → Gibbs N ν l →
      (l ≤ 1.05 → ¬TreeMarkov N v ν l →
        ∃ x : ℝ, 0 < x ∧ x ≤ 0.15 ∧ -0.1 ≤ log l-x ∧
          log d-log x+log l-x-t*(exp (log l-x)/(1+exp (log l-x))) ≤
            (d:ℝ)^(-2*z) ∧
          |d*(ν {ω | ω v = true}).toReal-(log d+log l-log x)| ≤ (d:ℝ)^(-2*z)) ∧
      (∀ b₁, Turn d t b₁ → l ≤ exp (b₁-(d:ℝ)^(-z)) → TreeMarkov N v ν l) := by
  obtain ⟨z,hz,h⟩ := coarse_rigidity_proved
  refine ⟨z,hz,eventually_atTop.mp ?_⟩
  filter_upwards [h,large_degree] with d hh hd
  refine ⟨hd.1,hh.1,field_nonempty hh.2.1,?_⟩
  intro V N v b ht m F hg s c ν hν hc t hs l hlow hG
  have h₁ (S : Finset V) : Tendsto (fun k => (c k).freq S) atTop
      (𝓝 (fun y => (ν {ω | readSpin S ω = y}).toReal)) := by
    simpa only [readSpin,funext_iff] using hc S
  obtain ⟨h₂,h₃⟩ := hh.2.2 V N v b ht m F hg s c ν hν h₁ t hs l hlow hG
  have hp := hd.1
  have hl : 0 < l := lt_of_lt_of_le (by positivity) hlow
  constructor
  · intro hu hne
    obtain ⟨x,hx,hb,hg',hm⟩ := h₂ hu (fun h' => hne (h'.raw ht hl))
    exact ⟨x,hx.1,hx.2,hb,hg',hm⟩
  · exact fun b₁ hb hact => (h₃ b₁ hb hact).raw ht hl

end
end Transition.Field
#print axioms Transition.Field.coarse_rigidity_semantic_proved
