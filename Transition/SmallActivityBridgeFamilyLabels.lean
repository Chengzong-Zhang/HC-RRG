import Transition.SmallActivityBridgeFamily
namespace Transition.BranchHeap
open Classical MeasureTheory
noncomputable section
variable {Ω : Type} [m : MeasurableSpace Ω]

structure Layer (b : ℕ) (l q : ℝ) (μ : Measure Ω) (M : Labels Ω)
    (spin : Ω → ℕ → Bool) (T : ℕ → Ω → Ω) (e : Fin b → ℕ → ℕ) : Prop
    extends Law b l q μ M spin T where
  split : Function.Bijective (fun p : Fin b × Option ℕ => p.2.elim p.1.val (e p.1))
  child : ∀ (i j : Fin b), e i j.val = b*(i.val+1)+j.val
  nested : ∀ (i : Fin b) (u : ℕ) (j : Fin b), e i (b*(u+1)+j.val) = b*(e i u+1)+j.val
  first_labels : ∀ (i : Fin b) (S : Set Ω), MeasurableSet S →
    (∀ v, ∀ᵐ x ∂μ, T (e i v) x ∈ S ↔ x ∈ S) → S ⊆ {x | spin x i.val = false} →
    ∀ M' : Labels Ω, M'.sets ≤ m →
    (∀ U, MeasurableSet[M'.sets] U → ∀ v, ∀ᵐ x ∂μ, T (e i v) x ∈ U ↔ x ∈ U) →
    Law b l q (μ.restrict S) M' (fun x v => spin x (e i v)) (fun v => T (e i v))

variable {b : ℕ} {l q : ℝ} {μ : Measure Ω} {M : Labels Ω}
  {spin : Ω → ℕ → Bool} {T : ℕ → Ω → Ω} {e : Fin b → ℕ → ℕ}

theorem add_labels (h : Law b l q μ (emptyLabels Ω) spin T)
    (M' : Labels Ω) (hm : M'.sets ≤ m)
    (hi : ∀ U, MeasurableSet[M'.sets] U → ∀ v, ∀ᵐ x ∂μ, T v x ∈ U ↔ x ∈ U)
    (hr : ∀ U, MeasurableSet[M'.sets] U →
      Law b l q (μ.restrict U) (emptyLabels Ω) spin T) :
    Law b l q μ M' spin T := by
  refine ⟨hm,h.read,h.toggle,hi,h.untouched,h.death,?_⟩
  intro U hU k w y
  have h' := (hr U hU).markov Set.univ MeasurableSet.univ k w y
  have he (E : Set Ω) : (μ.restrict U).real E = μ.real (U ∩ E) := by
    rw [measureReal_def,Measure.restrict_apply' (hm _ hU),Set.inter_comm,measureReal_def]
  simpa only [Set.univ_inter,he,Set.inter_assoc] using h'

namespace Family
variable (h : Family b l q μ M spin T e)
  (i : Fin b) (S : Set Ω) (hS : MeasurableSet S)
  (hs : ∀ v, ∀ᵐ x ∂μ, T (e i v) x ∈ S ↔ x ∈ S) (hp : S ⊆ {x | spin x i.val = false})

include h hS hs hp in
theorem first_labels (M' : Labels Ω) (hm : M'.sets ≤ m)
    (hi : ∀ U, MeasurableSet[M'.sets] U → ∀ v, ∀ᵐ x ∂μ, T (e i v) x ∈ U ↔ x ∈ U) :
    Law b l q (μ.restrict S) M' (fun x v => spin x (e i v)) (fun v => T (e i v)) := by
  refine add_labels (h.first i S hS hs hp) M' hm (fun U hU v => ae_restrict_of_ae (hi U hU v)) ?_
  intro U hU
  rw [Measure.restrict_restrict (hm _ hU)]
  refine h.first i (U ∩ S) ((hm _ hU).inter hS) ?_ (fun _ hx => hp hx.2)
  intro v
  filter_upwards [hi U hU v,hs v] with x hx hy
  exact and_congr hx hy

include h hS hs hp in
theorem second_labels (j : Fin b) (D : Set Ω) (hD : MeasurableSet D)
    (hd : ∀ v, ∀ᵐ x ∂μ.restrict S, T (e i (e j v)) x ∈ D ↔ x ∈ D)
    (hf : D ⊆ {x | spin x (e i j.val) = false})
    (M' : Labels Ω) (hm : M'.sets ≤ m)
    (hi : ∀ U, MeasurableSet[M'.sets] U → ∀ v, ∀ᵐ x ∂μ.restrict S,
      T (e i (e j v)) x ∈ U ↔ x ∈ U) :
    Law b l q ((μ.restrict S).restrict D) M'
      (fun x v => spin x (e i (e j v))) (fun v => T (e i (e j v))) := by
  refine add_labels (h.second i S hS hs hp j D hD hd hf) M' hm
    (fun U hU v => ae_restrict_of_ae (hi U hU v)) ?_
  intro U hU
  rw [Measure.restrict_restrict (hm _ hU)]
  refine h.second i S hS hs hp j (U ∩ D) ((hm _ hU).inter hD) ?_ (fun _ hx => hf hx.2)
  intro v
  filter_upwards [hi U hU v,hd v] with x hx hy
  exact and_congr hx hy

include h in
theorem toLayer : Layer b l q μ M spin T e :=
  ⟨h.toLaw,h.split,h.child,h.nested,h.first_labels⟩

include h hS hs hp in
theorem subLayer (M' : Labels Ω) (hm : M'.sets ≤ m)
    (hi : ∀ U, MeasurableSet[M'.sets] U → ∀ v, ∀ᵐ x ∂μ, T (e i v) x ∈ U ↔ x ∈ U) :
    Layer b l q (μ.restrict S) M' (fun x v => spin x (e i v)) (fun v => T (e i v)) e :=
  ⟨h.first_labels i S hS hs hp M' hm hi,h.split,h.child,h.nested,h.second_labels i S hS hs hp⟩
end Family
end
end Transition.BranchHeap
#print axioms Transition.BranchHeap.Family.subLayer
