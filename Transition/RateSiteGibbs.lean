import Transition.RateNormalize

namespace Transition.Band
noncomputable section
open Finset Classical MeasureTheory
variable {V : Type} {d : ℕ} {N : V → Fin d → V} {a : Forward N} {l : ℝ}
  {ν : Measure (V → Bool)} [IsProbabilityMeasure ν]

theorem SingleSite.gibbs (hs : SingleSite N ν l) (ht : TreeShape a) (hl : 0 ≤ l) :
    Gibbs N ν l := by
  intro S
  refine ⟨spec_measurable N l,?_⟩
  intro F g hg hg'
  have h : Test S g := ⟨hg,hg'⟩
  have he (s : V → Bool) : F (readSpin S s)*g s =
      ∑ y, F y*hit y g s := by simp [hit,mul_ite]
  have hw (s : V → Bool) :
      (∑ x, spec N l S s x*F x)*g s = ∑ y, F y*(spec N l S s y*g s) := by
    rw [sum_mul]
    exact sum_congr rfl fun _ _ => by ring
  simp_rw [hw,he]
  rw [integral_finset_sum _ (fun y _ => ((h.product hl N y).integrable (ν:=ν)).const_mul _),
    integral_finset_sum _ (fun y _ => (h.hit_int (ν:=ν) y).const_mul _)]
  apply sum_congr rfl
  intro y _
  rw [integral_const_mul,integral_const_mul,hs.configuration ht hl h y]

end
end Transition.Band
#print axioms Transition.Band.SingleSite.gibbs
