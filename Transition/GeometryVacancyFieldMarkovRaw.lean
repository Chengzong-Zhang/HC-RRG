import Transition.GeometryVacancyFieldMarkovSide
import Transition.GeometryVacancyFieldHomogeneous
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

def binaryTransition (q : ℝ) (a c : Bool) :=
  if c then (if a then 0 else q/(1-q)) else (1-(if a then 0 else q/(1-q)))

/-- Direct cylinder specification in spin notation. S may be any finite set
containing the parent and disjoint from the child's descendant half-tree. -/
def TreeMarkov (N : V → Fin d → V) (v : V) (ν : Measure (V → Bool)) (l : ℝ) :=
  ∃ q : ℝ, 0 < q ∧ q < 1/2 ∧ q = l*(1-q)*(1-q/(1-q))^d ∧
    ∀ w : V, (∃ k, w ∈ Band.radius N k v) →
      (ν {ω | ω w = true}).toReal = q ∧
      ∀ (i : Fin d) (S : Finset V) (hw : w ∈ S),
        (∀ z ∈ S, (∃ k, z ∈ Band.radius N k w) ∧ ¬Desc N w (N w i) z) →
      ∀ (y : ↑S → Bool) (c : Bool),
        (ν {ω | (∀ j : ↑S, ω j = y j) ∧ ω (N w i) = c}).toReal =
          (ν {ω | ∀ j : ↑S, ω j = y j}).toReal * binaryTransition q (y ⟨w,hw⟩) c

theorem Homogeneous.raw (h : Homogeneous b v ν l) (ht : TreeShape b) (hl : 0 < l) :
    TreeMarkov N v ν l := by
  obtain ⟨q,hq,h⟩ := h
  refine ⟨q,hq.1,hq.2.1,reference_raw hl hq,?_⟩
  intro w hw
  obtain ⟨h₁,h₂⟩ := h w hw
  refine ⟨h₁,?_⟩
  intro i S hw' hs y c
  let E := {ω | readSpin S ω = y}
  let A := fun c : Bool => {ω | readSpin S ω = y ∧ ω (N w i) = c}
  have hp : (ν (A true)).toReal = (ν E).toReal * (if y ⟨w,hw'⟩ then 0 else q/(1-q)) := by
    have he := h₂ i S (other_of_desc ht hs) y
    have hz : {ω | readSpin S ω = y ∧ ω w = false} = if y ⟨w,hw'⟩ then ∅ else E := by
      ext ω
      by_cases hω : readSpin S ω = y
      · have h₀ : ω w = y ⟨w,hw'⟩ := congrFun hω ⟨w,hw'⟩
        cases hy : y ⟨w,hw'⟩ <;> simp [E,hω,h₀,hy]
      · cases hy : y ⟨w,hw'⟩ <;> simp [E,hω,hy]
    rw [hz] at he
    unfold A
    rw [he]
    split <;> simp [transfer,mul_comm]
  have ht' : (ν E).toReal = (ν (A false)).toReal+(ν (A true)).toReal := by
    have hm : MeasurableSet (A true) :=
      (read_measurable S y).inter ((show Measurable (fun ω : V → Bool => ω (N w i))
        from measurable_pi_apply _) (measurableSet_singleton true))
    have hu : E = A false ∪ A true := by
      ext ω
      cases hω : ω (N w i) <;> simp [E,A,hω]
    have hd : Disjoint (A false) (A true) := Set.disjoint_left.mpr fun _ h₀ h₁ =>
      Bool.false_ne_true (h₀.2.symm.trans h₁.2)
    rw [hu]
    exact measureReal_union hd hm
  have he (ω : V → Bool) : (∀ j : ↑S, ω j = y j) ↔ readSpin S ω = y :=
    funext_iff.symm
  simp only [he]
  change (ν (A c)).toReal = (ν E).toReal * binaryTransition q (y ⟨w,hw'⟩) c
  cases c
  · simp only [binaryTransition,Bool.false_eq_true,if_false,mul_sub,mul_one]
    linarith only [ht',hp]
  · exact hp

end
end Transition.Field
#print axioms Transition.Field.Homogeneous.raw
