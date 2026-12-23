import Transition.GeometryVacancyFieldShellConstant
import Transition.GeometryVacancyFieldWalkLimit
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

def Reach (N : V → Fin d → V) (v w : V) := ∃ k, w ∈ Band.radius N k v

theorem Reach.neighbor (hw : Reach N v w) (i : Fin d) : Reach N v (N w i) := by
  obtain ⟨k,hk⟩ := hw
  induction k generalizing v with
  | zero =>
    simp only [Band.radius,mem_singleton] at hk
    subst v
    exact ⟨1,in_radius N 0 w i (by simp [Band.radius])⟩
  | succ k ih =>
    rw [Band.radius] at hk
    rcases mem_insert.mp hk with h|h
    · subst v
      exact ⟨1,in_radius N 0 w i (by simp [Band.radius])⟩
    obtain ⟨j,_,hj⟩ := mem_biUnion.mp h
    obtain ⟨r,hr⟩ := ih hj
    exact ⟨r+1,in_radius N r v j hr⟩

theorem constant_fields (ha : CoverLimit N v c ν id) (h : GibbsBalls b ν l hl)
    (hr : ∀ᶠ k in atTop, ∀ i, ((F k).neighborSet i).ncard = d)
    (ht : RootConstant N v ν l q) (hw : Reach N v w) :
    ∃ ψ : ℕ → ℕ, StrictMono ψ ∧
      ∀ᵐ ω ∂ν, ∀ i, Tendsto
        (fun k => Band.coord ((h.balls w).field (2*ψ k+1) ω) i) atTop (𝓝 q) := by
  obtain ⟨φ,hφ,ht⟩ := ht
  apply shell_constant (h.balls w).shell hφ
  intro i
  simp_rw [h.field]
  cases i with
  | none =>
    obtain ⟨k,hk⟩ := hw
    exact all_error ha h hr ht hk
  | some j =>
    obtain ⟨k,hk⟩ := hw.neighbor j
    exact all_error ha h hr ht hk

theorem odd_read (h : GibbsBalls b ν l hl) (w : V) (k : ℕ) (ω : V → Bool)
    (i : Option (Fin d)) :
    Band.coord ((h.balls w).field (2*k+1) ω) i =
      Band.coord (ballStar l hl (b.ball hl w (2*k+1) ω)) i := by
  rw [Balls.coord_eval,Balls.eval,show readAt (2*k+1) i = i from if_neg (by omega),
    (h.balls w).common k i]
  simp only [GibbsBalls.balls,Band.center,ite_false,if_neg (show (2*k+1)%2 ≠ 0 by omega)]

end
end Transition.Field
#print axioms Transition.Field.constant_fields
#print axioms Transition.Field.odd_read

