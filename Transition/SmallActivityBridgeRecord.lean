import Transition.SmallActivityBridgeBinary
namespace Transition.Table
noncomputable section
open Classical P8Hardcore Finset Filter
open scoped Topology
set_option maxHeartbeats 1000000
variable {V : Type} {B : ℝ}

/-- Record all finite toggle queries for both spins and marks. Thus
prepending a query is exact even on a noninjective lift. -/
abbrev Record (V : Type) := (V → List V → Bool) × (V → List V → ℝ)
abbrev Slot (V : Type) := (V × List V) ⊕ V × List V × ℕ

def pack (B : ℝ) (x : Record V) : Slot V → Bool
  | .inl (v,L) => x.1 v L
  | .inr (v,L,i) => code B (x.2 v L) i

def unpack (B : ℝ) (s : Slot V → Bool) : Record V :=
  (fun v L => s (.inl (v,L)), fun v L => max (-B) (min B
    (value B (fun i => s (.inr (v,L,i))))))

def Bounded (B : ℝ) (x : Record V) := ∀ v L, |x.2 v L| ≤ B

theorem unpack_bound (hB : 0 ≤ B) (s : Slot V → Bool) : Bounded B (unpack B s) := by
  intro v L
  exact abs_le.mpr ⟨le_max_left _ _,max_le (by linarith) (min_le_left _ _)⟩

theorem unpack_pack {x : Record V} (h : Bounded B x) : unpack B (pack B x) = x := by
  apply Prod.ext
  · rfl
  funext v L
  change max (-B) (min B (value B (code B (x.2 v L)))) = x.2 v L
  rw [value_code (h _ _),min_eq_right (abs_le.mp (h _ _)).2,max_eq_right (abs_le.mp (h _ _)).1]

theorem unpack_continuous (B : ℝ) : Continuous (unpack (V:=V) B) := by
  refine Continuous.prodMk (continuous_pi fun v => continuous_pi fun L => continuous_apply (.inl (v,L) : Slot V))
    (continuous_pi fun v => continuous_pi fun L => ?_)
  exact continuous_const.max (continuous_const.min
    ((value_continuous B).comp (continuous_pi fun i => continuous_apply (.inr (v,L,i) : Slot V))))
end
end Transition.Table
#print axioms Transition.Table.unpack_continuous
#print axioms Transition.Table.unpack_pack