import Transition.LayerBadWeight
import Transition.LayerTerms
import Transition.PairingInsertion

namespace Transition
noncomputable section
open Classical Finset
variable {n d : ℕ}

def admissibleExterior (B : Finset (Fin n)) (σ : Bool) (r : Record n d) :=
  σ = true → ∀ xy ∈ r, xy.1.1 ∉ B

theorem admissibleExterior_iff (S B : Finset (Fin n)) (σ : Bool) (p : Pairing n d) :
    admissibleExterior B σ (observe S B σ p) ↔ (σ = true → noInternalPairs B p) := by
  constructor
  · intro h hσ x hx hy
    exact h hσ (x,p.val x) (mem_filter.mpr ⟨mem_univ _,hy,Or.inl hσ,rfl⟩) hx
  · intro h hσ xy hxy hx
    have he := (mem_filter.mp hxy).2
    exact h hσ xy.1 hx (he.2.2.symm ▸ he.1)

def layerBadTerm (S B : Finset (Fin n)) (σ : Bool) (w β : ℝ)
    (good : Record n d → Prop) (level : Record n d → ℝ) (p : Pairing n d) :=
  if good (observe S B σ p) ∧ insertionSum S B σ p β ≤ level (observe S B σ p)
  then layerTerm S B σ w p else 0

private theorem agree_ite {P : Prop} {i j : Decidable P} {a b : ℝ} :
    @ite ℝ P i a b = @ite ℝ P j a b := by
  rw [Subsingleton.elim i j]

private theorem bool_frame (h g c b : Prop) [Decidable h] [Decidable g] [Decidable c] [Decidable b] (w : ℝ) :
    (if h then (if (g ∧ c) ∧ b then (if c then w else 0) else 0) else 0) =
    (if g ∧ b then (if h ∧ c then w else 0) else 0) := by
  by_cases a : c <;> by_cases d : h <;> simp [a,d]

set_option maxHeartbeats 1200000 in
theorem term_bad_weight (S B : Finset (Fin n)) (σ : Bool) (hSB : Disjoint S B)
    (good : Record n d → Prop) (level : Record n d → ℝ) {w β η ε : ℝ}
    (hw : 0 ≤ 1+w) (hβ : 0 < β) (hη : 0 ≤ η) (hε : 0 ≤ ε)
    (hlevel : ∀ p : Pairing n d, noInternalPairs S p → good (observe S B σ p) →
      admissibleExterior B σ (observe S B σ p) →
      level (observe S B σ p) ≤
        (1-η)*(candidateVertices S B σ p).card * insertionMean S B σ p β)
    (hbound : ∀ p : Pairing n d, noInternalPairs S p → good (observe S B σ p) →
      admissibleExterior B σ (observe S B σ p) →
      exposureTailBound S B σ p β η ≤ ε) :
    (∑ p : Pairing n d, layerBadTerm S B σ w β good level p) ≤
      ε * ∑ p : Pairing n d, layerTerm S B σ w p := by
  let obs : Pairing n d → Record n d := observe S B σ
  let accept (r : Record n d) := good r ∧ admissibleExterior B σ r
  let bad (p : Pairing n d) := insertionSum S B σ p β ≤ level (obs p)
  let wt (r : Record n d) :=
    if admissibleExterior B σ r then (1+w)^(residual S r).card else 0
  have hw' (r) : 0 ≤ wt r := by
    dsimp only [wt]
    split <;> simp [pow_nonneg hw]
  have htail (p : Pairing n d) (hp : noInternalPairs S p) (ha : accept (obs p)) :
      (∑ q : ExposureAndIndependent S B σ p, if bad q.val then (1:ℝ) else 0) /
        Fintype.card (ExposureAndIndependent S B σ p) ≤ ε := by
    have h := (insertion_lower_tail S B σ hSB p hp hβ hη
      (hlevel p hp ha.1 ha.2)).trans (hbound p hp ha.1 ha.2)
    refine (le_of_eq ?_).trans h
    apply congrArg (· / (Fintype.card (ExposureAndIndependent S B σ p):ℝ))
    exact sum_congr rfl fun q _ => by dsimp only [bad,obs]; rw [q.property.1]
  have h := layer_fiber_weight_general S B σ accept bad wt hw' hε htail
  dsimp only at h
  simp only [sum_filter] at h
  have hh (p : Pairing n d) :
      (if noInternalPairs S p then wt (obs p) else 0) = layerTerm S B σ w p := by
    simp only [wt,obs,admissibleExterior_iff,residual_eq,layerTerm,ite_and]
  have hb (p : Pairing n d) :
      (if noInternalPairs S p then (if accept (obs p) ∧ bad p then wt (obs p) else 0) else 0) =
        layerBadTerm S B σ w β good level p := by
    simp only [layerBadTerm,accept,bad,wt,obs,admissibleExterior_iff,residual_eq,layerTerm]
    exact bool_frame _ _ _ _ _
  calc
    _ = ∑ p : Pairing n d, if noInternalPairs S p then
        (if accept (obs p) ∧ bad p then wt (obs p) else 0) else 0 :=
      sum_congr rfl fun p _ => (hb p).symm
    _ ≤ _ := by
      refine le_trans (le_of_eq ?_) h
      exact sum_congr rfl fun p _ => if_congr Iff.rfl agree_ite rfl
    _ = _ := congrArg (ε * ·) (sum_congr rfl fun p _ => hh p)

def pairingBadLayerMass (σ : Bool) (m i : ℕ) (w β : ℝ)
    (good : Finset (Fin n) → Finset (Fin n) → Record n d → Prop)
    (level : Finset (Fin n) → Finset (Fin n) → Record n d → ℝ) (p : Pairing n d) :=
  ∑ x ∈ layerPairs n m i, layerBadTerm x.1 x.2 σ w β (good x.1 x.2) (level x.1 x.2) p

theorem bad_layer_expectation (σ : Bool) (m i : ℕ) {w β η ε : ℝ}
    (good : Finset (Fin n) → Finset (Fin n) → Record n d → Prop)
    (level : Finset (Fin n) → Finset (Fin n) → Record n d → ℝ)
    (hw : 0 ≤ 1+w) (hβ : 0 < β) (hη : 0 ≤ η) (hε : 0 ≤ ε)
    (hlevel : ∀ S B, (S,B) ∈ layerPairs n m i → ∀ p : Pairing n d,
      noInternalPairs S p → good S B (observe S B σ p) →
      admissibleExterior B σ (observe S B σ p) →
      level S B (observe S B σ p) ≤
        (1-η)*(candidateVertices S B σ p).card * insertionMean S B σ p β)
    (hbound : ∀ S B, (S,B) ∈ layerPairs n m i → ∀ p : Pairing n d,
      noInternalPairs S p → good S B (observe S B σ p) →
      admissibleExterior B σ (observe S B σ p) →
      exposureTailBound S B σ p β η ≤ ε) :
    (∑ p : Pairing n d, pairingBadLayerMass σ m i w β good level p) /
      Fintype.card (Pairing n d) ≤
        ε*((∑ p : Pairing n d, pairingLayerMass σ m i w p) / Fintype.card (Pairing n d)) := by
  rw [← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  unfold pairingBadLayerMass pairingLayerMass
  rw [sum_comm, sum_comm (s:=univ),mul_sum]
  refine sum_le_sum fun x hx => ?_
  exact term_bad_weight x.1 x.2 σ (mem_filter.mp hx).2 (good x.1 x.2) (level x.1 x.2)
    hw hβ hη hε (hlevel x.1 x.2 hx) (hbound x.1 x.2 hx)

end
end Transition
