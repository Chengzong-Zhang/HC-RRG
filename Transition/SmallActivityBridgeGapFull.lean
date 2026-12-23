import Transition.SmallActivityBridgeGap
import Transition.SmallActivityBridgeHostFamily
namespace Transition.Bridge
open P8Hardcore Finset Real Local Filter Topology
noncomputable section
open Classical
set_option maxHeartbeats 1200000
variable {d : ℕ} {n : ℕ → ℕ} {G : ∀ i, Graph (n i)} {v : ℕ → ℝ}
  {g : ∀ i, Field (G i)} {R : ∀ i, State (G i) → ℝ} {T : ℕ → Option ℕ}


def FamilyGap (A : Family) (c : ℝ) :=
  ∀ᶠ m in atTop, ∀ J : Graph m, ∀ z : ℝ, A m J z →
    c/((1+1.05)*m) ≤ gap J z

theorem gapfull_of_compact (A : Family)
    (hv : ∀ m J z, A m J z → DegreeLE J d ∧ 0 < z ∧ z ≤ 1.05)
    (hc : FamilyCompact A) :
    ∃ c : ℝ, 0 < c ∧ FamilyCoercive A c ∧ FamilyGap A c := by
  obtain ⟨c,hc',hk⟩ := coercive_of_compact A hv hc
  refine ⟨c,hc',hk,?_⟩
  filter_upwards [hk,eventually_gt_atTop 0] with m hm hm'
  intro J z h
  haveI : Nonempty (Fin m) := Fin.pos_iff_nonempty.mp hm'
  exact gap_of_K J (hv _ _ _ h).2.1 (hv _ _ _ h).2.2 hc' (hm J z h)

theorem gapfull_or_obstruction (hd : 3 ≤ d) {a : ℝ} (ha : 0 < a) (ha' : a ≤ 1) (A : Family)
    (hv : ∀ m J z, A m J z → DegreeLE J d ∧ a ≤ z ∧ z ≤ 1.05)
    (hh : ∀ n : ℕ → ℕ, ∀ G : ∀ i, Graph (n i), ∀ v : ℕ → ℝ, Tendsto n atTop atTop →
      (∀ i, A (n i) (G i) (v i)) → RandomMark.Hosts n G) :
    (∃ c : ℝ, 0 < c ∧ FamilyCoercive A c ∧ FamilyGap A c) ∨
    ∃ n : ℕ → ℕ, ∃ G : ∀ i, Graph (n i), ∃ v : ℕ → ℝ,
      Tendsto n atTop atTop ∧ (∀ i, A (n i) (G i) (v i)) ∧
      ∃ R T g M φ y, Envelope n G v R ∧ IncreasingCut T ∧ Obstruction n G v R T g M φ y := by
  by_cases h : FamilyCompact A
  · exact Or.inl (gapfull_of_compact (d:=d) A (fun m J z hA =>
      ⟨(hv m J z hA).1,ha.trans_le (hv m J z hA).2.1,(hv m J z hA).2.2⟩) h)
  right
  unfold FamilyCompact at h
  push_neg at h
  obtain ⟨n,G,v,hn,hA,hc⟩ := h
  exact ⟨n,G,v,hn,hA,(compact_or_obstruction hd ha ha' hn (hh n G v hn hA)
    (Eventually.of_forall fun i => hv _ _ _ (hA i))).resolve_left hc⟩
end
end Transition.Bridge

#print axioms Transition.Bridge.gapfull_of_compact
#print axioms Transition.Bridge.gapfull_or_obstruction
