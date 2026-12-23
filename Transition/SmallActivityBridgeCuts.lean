import Transition.SmallActivityBridgeExtract
namespace Transition.Bridge
open P8Hardcore Finset Real Local Filter Topology
noncomputable section
open Classical
set_option maxHeartbeats 1200000
variable {d : ℕ} {n : ℕ → ℕ} {G : ∀ i, Graph (n i)} {v : ℕ → ℝ}
  {g : ∀ i, Field (G i)} {R : ∀ i, State (G i) → ℝ} {T : ℕ → Option ℕ}

def AllCuts (n : ℕ → ℕ) (G : ∀ i, Graph (n i)) (v : ℕ → ℝ) :=
  ∀ g : ∀ i, Field (G i), Closing.UnitAngular n G v g → ∀ T, IncreasingCut T →
    ∃ b : ℝ, 0 < b ∧ ∀ᶠ i in atTop, b ≤ Angle.trunc (G i) (RandomMark.uniform n v i) (g i) (T i)

theorem AllCuts.finite (hc : AllCuts n G v) : Closing.CompactAt n G v := by
  intro g hg k hk
  refine hc g hg (fun i => some (k i)) ?_
  intro m
  filter_upwards [hk.eventually (eventually_ge_atTop m)] with i h
  intro r hr
  exact h.trans_eq (Option.some.inj hr)

theorem AllCuts.full (hc : AllCuts n G v) (hg : Closing.UnitAngular n G v g) :
    ∃ b : ℝ, 0 < b ∧ ∀ᶠ i in atTop, b ≤ K (G i) (RandomMark.uniform n v i) (g i) := by
  exact hc g hg (fun _ => none) (fun _ => Eventually.of_forall fun _ r h => by contradiction)

/-- Any failure of compactness yields a diffuse counterexample with positive
limiting energy and a convergent sequence of all its finite-radius energies. -/
theorem compact_or_obstruction (hd : 3 ≤ d) {a : ℝ} (ha : 0 < a) (ha' : a ≤ 1)
    (hn : Tendsto n atTop atTop) (hh : RandomMark.Hosts n G)
    (hv : ∀ᶠ i in atTop, DegreeLE (G i) d ∧ a ≤ v i ∧ v i ≤ 1.05) :
    AllCuts n G v ∨ ∃ R T g M φ y,
      Envelope n G v R ∧ IncreasingCut T ∧ Obstruction n G v R T g M φ y := by
  by_cases h : ∀ R T, Envelope n G v R → IncreasingCut T → DiffuseLower n G v R T
  · exact Or.inl fun g hg T ht => compact_of_diffuse hd ha ha' hh hv hg ht
      (h _ T (rad_envelope hg) ht)
  right
  obtain ⟨R,h⟩ := not_forall.mp h
  obtain ⟨T,h⟩ := not_forall.mp h
  obtain ⟨hr,h⟩ := Classical.not_imp.mp h
  obtain ⟨ht,h⟩ := Classical.not_imp.mp h
  obtain ⟨g,M,φ,y,ho⟩ := extract_bad hd ha hn hv ht hr h
  exact ⟨R,T,g,M,φ,y,hr,ht,ho⟩

theorem Obstruction.violation {M : ℝ} {φ : ℕ → ℕ} {y : ℕ → ℝ}
    (ho : Obstruction n G v R T g M φ y) :
    (1+y 0)*y 1 + y 2 + energySup y < y 1/4 :=
  lt_of_le_of_lt (add_le_add le_rfl ho.limit) ho.fails
end
end Transition.Bridge

#print axioms Transition.Bridge.compact_or_obstruction