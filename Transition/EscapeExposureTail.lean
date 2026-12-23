import Transition.EscapeExpose
import Transition.EscapeBlock

namespace Transition.EscapeMarks
noncomputable section
open Real Finset Classical Vacancy
variable {n d : ℕ} {C : Type} [Fintype C] (S B : Finset (Fin n)) (p : Pairing n d)

def exposedLaw (f : Fin n → C) (b : C)
    (e : remainingSource S B true p ↪ remainingPool S B true p) :=
  empirical (paint (sourceColor S B p f) b e)

theorem exposedLaw_prob [Nonempty (remainingPool S B true p)] (f : Fin n → C) (b : C)
    (e : remainingSource S B true p ↪ remainingPool S B true p) :
    P8Hardcore.IsProbability (exposedLaw S B p f b e) :=
  ⟨fun _ => by unfold exposedLaw empirical; positivity,empirical_sum _⟩

theorem exposedLaw_sum [Nonempty (remainingPool S B true p)] (hSB : Disjoint S B)
    (f : Fin n → C) (b : C) (r : C → ℝ) (hb : r b = 0)
    (e : remainingSource S B true p ↪ remainingPool S B true p) :
    Fintype.card (remainingPool S B true p)*expectation (exposedLaw S B p f b e) r =
    ∑ u ∈ S, ((d:ℝ)-hitsB B p u)*r (f u) :=
  (paint_moment (sourceColor S B p f) b e r hb).trans (source_sum S B p hSB f r)

def allStubs (Y : Finset (Fin n)) (hY : Y ⊆ candidateVertices S B true p) :
    ({v // v ∈ Y} × Fin d) ↪ remainingPool S B true p :=
  let i : {v // v ∈ Y} ↪ {v // v ∈ candidateVertices S B true p} :=
    ⟨fun v => ⟨v.val,hY v.property⟩,fun _ _ e => Subtype.ext (congrArg (fun x : {v // v ∈ candidateVertices S B true p} => x.val) e)⟩
  (i.prodMap (Function.Embedding.refl _)).trans (allCandidateStubs S B true p)

def colorProb {E : Type} [Fintype E] (w : C → ℝ) (T : (E → C) → Prop) :=
  ∑ g, if T g then colorWeight w g else 0

set_option maxHeartbeats 350000 in
theorem exposure_bound (hp : noInternalPairs S p) (f : Fin n → C) (b : C)
    (Y : Finset (Fin n)) (hY : Y ⊆ candidateVertices S B true p)
    (test : ({v // v ∈ Y} → Fin d → C) → Prop) {r : ℝ} (hr : 0 ≤ r)
    (ht : ∀ e : remainingSource S B true p ↪ remainingPool S B true p,
      colorProb (exposedLaw S B p f b e)
        (fun g => test (fun v j => g (allStubs S B p Y hY (v,j)))) ≤ r) :
    (∑ q : ExposureAndIndependent S B true p,
      if test (fun v => partnerPalette S f b q.val v.val) then (1:ℝ) else 0) /
      Fintype.card (ExposureAndIndependent S B true p) ≤
      ((Fintype.card (remainingPool S B true p):ℝ)+1)^Fintype.card C*r := by
  let T := fun g : remainingPool S B true p → C =>
    test (fun v j => g (allStubs S B p Y hY (v,j)))
  let F := fun e : remainingSource S B true p ↪ remainingPool S B true p => if T (paint (sourceColor S B p f) b e) then (1:ℝ) else 0
  refine (le_of_eq ?_).trans (injection_condition (sourceColor S B p f) b T hr ht)
  refine Eq.trans ?_ (exposure_uniform_partners S B true p hp F)
  apply congrArg (fun a : ℝ => a/Fintype.card (ExposureAndIndependent S B true p))
  apply sum_congr rfl
  intro q _
  have hh : (fun v : {v // v ∈ Y} => partnerPalette S f b q.val v.val) =
      fun v j => paint (sourceColor S B p f) b (exposurePartnerMap S B true p hp q)
        (allStubs S B p Y hY (v,j)) := by
    funext v j
    exact partner_placement S B p hp q f b ⟨v.val,hY v.property⟩ j
  rw [hh]

set_option maxHeartbeats 350000 in
theorem exposure_lower [Nonempty (remainingPool S B true p)] (hp : noInternalPairs S p)
    (f : Fin n → C) (b : C) (U : (Fin d → C) → ℝ) (hU : ∀ x, 0 ≤ U x)
    {v δ y : ℝ} (hv : 0 < v) (hδ : 0 ≤ δ)
    (ht : ∀ e : remainingSource S B true p ↪ remainingPool S B true p,
      let w := exposedLaw S B p f b e
      expectation (colorWeight w) (fun x => U x ^ 2) ≤ v ∧
      y ≤ expectation (colorWeight w) U - δ) :
    (∑ q : ExposureAndIndependent S B true p, if
      (∑ i ∈ candidateVertices S B true q.val, U (partnerPalette S f b q.val i)) ≤
      (candidateVertices S B true p).card*y then (1:ℝ) else 0) /
      Fintype.card (ExposureAndIndependent S B true p) ≤
      ((Fintype.card (remainingPool S B true p):ℝ)+1)^Fintype.card C *
      exp (-((candidateVertices S B true p).card:ℝ)*δ^2/(2*v)) := by
  let Y := candidateVertices S B true p
  let T := fun g : {i // i ∈ Y} → Fin d → C => (∑ i, U (g i)) ≤ Y.card*y
  refine (le_of_eq ?_).trans (exposure_bound S B p hp f b Y (Subset.refl Y) T
    (exp_nonneg _) (fun e => ?_))
  · apply congrArg (fun a : ℝ => a/Fintype.card (ExposureAndIndependent S B true p))
    apply sum_congr rfl
    intro q _
    have hC : candidateVertices S B true q.val = Y := by
      unfold Y candidateVertices
      rw [q.property.1]
    rw [hC,Finset.sum_subtype Y (fun _ => Iff.rfl)
      (fun i => U (partnerPalette S f b q.val i))]
  · have hb := candidate_lower (allStubs S B p Y (Subset.refl Y)) (exposedLaw S B p f b e)
      U (exposedLaw_prob S B p f b e) hU hv hδ (ht e).1 (ht e).2
    rw [Fintype.card_coe] at hb
    exact hb

end
end Transition.EscapeMarks
#print axioms Transition.EscapeMarks.exposure_lower
#print axioms Transition.EscapeMarks.exposedLaw_sum
