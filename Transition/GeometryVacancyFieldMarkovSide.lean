import Transition.GeometryVacancyFieldMarkovRead
import Transition.GeometryVacancyFieldAllSites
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

/-- Vertices reached by a nonbacktracking path starting with the edge p → u. -/
inductive Desc (N : V → Fin d → V) : V → V → V → Prop
  | start (p u : V) : Desc N p u u
  | step (p u : V) (j : Fin d) (z : V) :
      N u j ≠ p → Desc N u (N u j) z → Desc N p u z

theorem desc_of_sites {z : V} {i : Fin d} {k : ℕ} (h : z ∈ b.sites k w i) :
    Desc N w (N w i) z := by
  induction k generalizing w i with
  | zero => simp [Forward.sites] at h
  | succ k ih =>
    rw [Forward.sites] at h
    rcases mem_insert.mp h with rfl|h
    · exact .start _ _
    obtain ⟨j,_,hj⟩ := mem_biUnion.mp h
    exact .step _ _ _ _ (b.away w i j) (ih hj)

theorem other_of_desc (ht : TreeShape b) {i : Fin d} {S : Finset V}
    (hs : ∀ z ∈ S, (∃ k, z ∈ Band.radius N k w) ∧ ¬Desc N w (N w i) z) :
    OtherSide b w i S := by
  intro z hz
  obtain ⟨⟨k,hk⟩,hh⟩ := hs z hz
  rw [ht.ball] at hk
  rcases mem_insert.mp hk with hz'|hz'
  · exact Or.inl hz'
  obtain ⟨j,_,hj⟩ := mem_biUnion.mp hz'
  exact Or.inr ⟨j,fun he => hh (he ▸ desc_of_sites hj),k,hj⟩

theorem reference_raw (hl : 0 < l) (hq : Reference d l q) :
    q = l*(1-q)*(1-q/(1-q))^d := by
  have hp := hq.1
  have hh : 0 < 1-q := by linarith [hq.2.1]
  have hh' : 0 < 1-q/(1-q) := sub_pos.mpr ((div_lt_one hh).mpr (by linarith [hq.2.1]))
  have he : l*(1-q)/q = ((1-q/(1-q))^d)⁻¹ := by
    apply Real.log_injOn_pos (by exact div_pos (mul_pos hl hh) hp)
      (by exact inv_pos.mpr (pow_pos hh' d))
    rw [log_inv,log_pow,← z,hq.2.2,phi]
    ring
  rw [← one_div,div_eq_div_iff (by positivity) (by positivity),one_mul] at he
  exact he.symm

end
end Transition.Field
#print axioms Transition.Field.other_of_desc
#print axioms Transition.Field.reference_raw
