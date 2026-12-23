import Transition.SmallActivityBridgeGibbs
import Transition.GeometryVacancyFieldSpecs
namespace Transition.Band
noncomputable section
open Classical P8Hardcore Finset SimpleGraph Filter MeasureTheory
open scoped Topology
set_option maxHeartbeats 1000000
variable {V : Type} {d : ℕ} {T : SimpleGraph V} {N : V → Fin d → V} {o : V}

def RandomCover.graph {m : ℕ} {J : Graph m} {s : Fin m → Bool}
    (c : RandomCover N o J s) (hN : TreePorts T N) : GraphCover T o J s where
  W := c.W
  m := c.space
  law := c.law
  probability := c.prob
  image := c.proj
  localBij := by
    filter_upwards [c.cover] with w hw
    intro v
    constructor
    · intro u hu
      obtain ⟨j,rfl⟩ := hN.complete v u hu
      exact hw.adj v j
    constructor
    · intro u hu y hy he
      obtain ⟨j,rfl⟩ := hN.complete v u hu
      obtain ⟨k,rfl⟩ := hN.complete v y hy
      exact congrArg (N v) (hw.simple v he)
    · intro j hj
      obtain ⟨k,hk⟩ := hw.onto v j hj
      exact ⟨N v k,hN.adj v k,hk⟩
  measurable := c.measurable
  uniform := c.uniform
  cylinder := c.cylinder

theorem continuous_spin_approx {f : (V → Bool) → ℝ} (hf : Continuous f)
    (hb : ∀ x, 0 ≤ f x ∧ f x ≤ 1) {ε : ℝ} (he : 0 < ε) :
    ∃ S : Finset V, ∃ g : (↑S → Bool) → ℝ,
      (∀ x, 0 ≤ g x ∧ g x ≤ 1) ∧ ∀ x, |f x - g (readSpin S x)| ≤ ε := by
  let A := {p : (V → Bool) × (V → Bool) | ε ≤ |f p.1 - f p.2|}
  have ha : IsCompact A := (isClosed_le continuous_const
    ((hf.comp continuous_fst).sub (hf.comp continuous_snd)).abs).isCompact
  let U (i : V) := {p : (V → Bool) × (V → Bool) | p.1 i ≠ p.2 i}
  have hu (i) : IsOpen (U i) := isOpen_ne_fun ((continuous_apply i).comp continuous_fst)
    ((continuous_apply i).comp continuous_snd)
  have hsub : A ⊆ ⋃ i, U i := by
    rintro ⟨x,y⟩ hxy
    by_contra h
    have h' : x = y := funext fun i => by
      by_contra hh
      exact h (Set.mem_iUnion.mpr ⟨i,hh⟩)
    change ε ≤ |f x-f y| at hxy
    rw [h',sub_self,abs_zero] at hxy
    exact not_le_of_gt he hxy
  obtain ⟨S,hS⟩ := ha.elim_finite_subcover U hu hsub
  let lift (a : ↑S → Bool) (i : V) := if h : i ∈ S then a ⟨i,h⟩ else false
  refine ⟨S,fun a => f (lift a),fun _ => hb _,fun x => ?_⟩
  by_contra! h
  obtain ⟨i,hi⟩ := Set.mem_iUnion.mp (hS (show (x,lift (readSpin S x)) ∈ A from h.le))
  obtain ⟨hi,hu⟩ := Set.mem_iUnion.mp hi
  exact hu (by simp [lift,hi,readSpin])

end
end Transition.Band
#print axioms Transition.Band.continuous_spin_approx