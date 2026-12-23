import Transition.TableTail
import Transition.SmallActivityBridgeH
namespace Transition.Table
noncomputable section
open Classical P8Hardcore Finset Filter MeasureTheory BranchHeap Band
open scoped Topology ENNReal
set_option maxHeartbeats 1200000
variable {V : Type} {d : ℕ} {N : V → Fin d → V} {o : V} {T : SimpleGraph V}
  {ν μ : Measure (Record V)} {C B : ℝ} {y : ℕ → ℝ} {l : ℝ} {D : Set V}

variable {x z w : Record V} {i : V} {L M : List V} {J A S : Finset V}



theorem Perfect.remote_change (hx : Perfect N x) (hN : TreePorts T N)
    (hi : o ≠ i ∧ ¬ T.Adj o i) (l : ℝ) :
    remoteCost T N o l i x = l^2 * changeCost N o i x := by
  rw [remoteCost,if_pos hi]
  by_cases h : x ∈ freeSet N o
  · rw [(free_eq _ _ _).mpr h,mul_one]
  have h' : ¬Table.legal N o (shift i x) := by
    intro hh
    exact h ⟨(hx.valid.fixed [] i o hi.1.symm).symm.trans hh.1,fun j =>
      (hx.valid.fixed [] i (N o j) (fun e => hi.2 (e.symm ▸ hN.adj _ _))).symm.trans (hh.2 j)⟩
  have h₀ := hx.valid.legal_support (o:=o) h
  have h₁ : x.2 o [i] = 0 := (hx.step i).valid.legal_support h'
  rw [changeCost,h₀,h₁,sub_zero,zero_pow (by decide : 2 ≠ 0),mul_zero,mul_zero,mul_zero]

theorem seen_restrict {φ : ℕ ↪ V} {f : Record V → ℝ} (hf : AEStronglyMeasurable[seen φ ν] f ν)
    (E : Set (Record V)) (c : ℝ≥0∞) :
    AEStronglyMeasurable[seen φ (c • ν.restrict E)] f (c • ν.restrict E) := by
  have h : (invariantLabels ν (Set.range φ)).sets ≤
      (invariantLabels (c • ν.restrict E) (Set.range φ)).sets := by
    intro A hA
    change Stable ν _ A at hA
    exact ⟨hA.1,fun i hi => Measure.ae_smul_measure (ae_restrict_of_ae (hA.2 i hi)) c⟩
  have he : seen φ ν ≤ seen φ (c • ν.restrict E) := sup_le_sup h le_rfl
  obtain ⟨g,hg,hg'⟩ := hf
  exact ⟨g,hg.mono he,Measure.ae_smul_measure (ae_restrict_of_ae hg') c⟩

end
end Transition.Table


#print axioms Transition.Table.Perfect.remote_change
#print axioms Transition.Table.seen_restrict
