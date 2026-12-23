import Transition.SmallActivityBridgeLeaf
namespace Transition.TreeLaw
open Classical P8Hardcore Finset SimpleGraph Filter MeasureTheory
open scoped Topology
noncomputable section
set_option maxHeartbeats 1000000
variable {V : Type} {d : ℕ} {T : SimpleGraph V} {l : ℝ}
  {μ ν : Measure (V → Bool)}

theorem fixed_unique {q p : ℝ} (hl : 0 ≤ l)
    (hq : 0 < q) (hq' : q < 1/2) (hqe : q = l*(1-q)*(1-q/(1-q))^d)
    (hp : 0 < p) (hp' : p < 1/2) (hpe : p = l*(1-p)*(1-p/(1-p))^d) : q = p := by
  have h (a b : ℝ) (ha : 0 < a) (hb : b < 1/2)
      (h₁ : a = l*(1-a)*(1-a/(1-a))^d) (h₂ : b = l*(1-b)*(1-b/(1-b))^d) : b ≤ a := by
    by_contra! hab
    have hb' : 0 < 1-b := by linarith
    have ht : a/(1-a) ≤ b/(1-b) :=
      div_le_div₀ (ha.trans hab).le hab.le hb' (by linarith)
    have hu : 0 ≤ 1-b/(1-b) := sub_nonneg.mpr ((div_le_one hb').mpr (by linarith))
    exact not_le_of_gt hab (h₂.le.trans ((mul_le_mul
      (mul_le_mul_of_nonneg_left (sub_le_sub_left hab.le 1) hl)
      (pow_le_pow_left₀ hu (sub_le_sub_left ht 1) d) (pow_nonneg hu _)
      (mul_nonneg hl (by linarith))).trans h₁.ge))
  exact le_antisymm (h p q hp hq' hpe hqe) (h q p hq hp' hqe hpe)

def event (S : Finset V) (x : V → Bool) := {ω : V → Bool | ∀ i : ↑S, ω i = x i}

theorem event_read (S : Finset V) (x : V → Bool) :
    event S x = {ω | Band.readSpin S ω = Band.readSpin S x} := by
  ext ω
  simp only [event,Set.mem_setOf_eq,funext_iff,Band.readSpin]

theorem event_insert (S : Finset V) (u : V) (x : V → Bool) :
    event (insert u S) x = {ω | (∀ i : ↑S, ω i = x i) ∧ ω u = x u} := by
  ext ω
  simp [event,Subtype.forall,and_comm]

theorem event_update (S : Finset V) (w : V) (x : V → Bool) (b : Bool) (hw : w ∉ S) :
    event (insert w S) (Function.update x w b) = {ω | ω ∈ event S x ∧ ω w = b} := by
  rw [event_insert]
  ext ω
  have h (i : ↑S) : i.val ≠ w := by rintro he;exact hw (he ▸ i.property)
  simp only [Set.mem_setOf_eq,event,Function.update_self,Function.update_of_ne (h _)]

theorem event_split [IsProbabilityMeasure μ] (S : Finset V) (w : V) (x : V → Bool) (hw : w ∉ S) :
    μ.real (event S x) = μ.real (event (insert w S) (Function.update x w true)) +
      μ.real (event (insert w S) (Function.update x w false)) := by
  rw [← measureReal_union]
  · rw [event_update S w x true hw,event_update S w x false hw]
    apply congrArg μ.real
    ext ω
    cases h : ω w <;> simp [h]
  · rw [event_update S w x true hw,event_update S w x false hw]
    exact Set.disjoint_left.mpr fun _ h k => (by decide : true ≠ false) (h.2.symm.trans k.2)
  · rw [event_read]
    exact Band.read_measurable _ _

end
end Transition.TreeLaw
#print axioms Transition.TreeLaw.fixed_unique
#print axioms Transition.TreeLaw.event_split