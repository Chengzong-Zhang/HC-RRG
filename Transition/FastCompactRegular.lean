import Transition.GeometryVacancyFineNearRegular
import Transition.SmallActivityRapidAssembly

namespace Transition

open Filter P8Hardcore
noncomputable section

/-- The exact fast window comes from the refined spin estimate of §7.
The compactness obstruction is the common analytic input for the fast
coercivity proof and for the slow-side gradient argument. -/
theorem fastCompact_of_no_badLimit (h : ∀ᶠ d in atTop, ¬ Table.BadLimit d) :
    Bridge.FastCompact := by
  filter_upwards [h, Table.fine_rigidity, large_degree, eventually_ge_atTop (3 : ℕ)]
    with d hbad hfine hd hthree s b₁ hs hb₁
  let B : ∀ m, Graph m → Prop := fun m J =>
    Field.Fine.Refined.Event d m J ∧ (Local.DegreeLE J d → Table.Lower J (WeakSpectral.cost d))
  have hlog : 1 ≤ L d := by linarith only [hd.2]
  exact ⟨B, Relaxed.whp_and hfine.1 (Table.lower_whp hd.1 hlog),
    Table.regular_compact hthree hbad hfine.2 hs hb₁⟩

theorem theorem142_of_no_badLimit (h : ∀ᶠ d in atTop, ¬ Table.BadLimit d) :
    Bridge.FastCoercivity :=
  Bridge.fastCoercivity_of_compact (fastCompact_of_no_badLimit h)

theorem theorem12_of_no_badLimit (h : ∀ᶠ d in atTop, ¬ Table.BadLimit d) : Theorem12 :=
  Bridge.theorem12_of_fastCompact (fastCompact_of_no_badLimit h)

end
end Transition

#print axioms Transition.theorem142_of_no_badLimit
#print axioms Transition.theorem12_of_no_badLimit
