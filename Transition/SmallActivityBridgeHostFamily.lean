import Transition.SmallActivityBridgeUnit
namespace Transition.Bridge
open P8Hardcore Finset Real Local Filter Topology
noncomputable section
open Classical
set_option maxHeartbeats 1200000
variable {d : ℕ} {n : ℕ → ℕ} {G : ∀ i, Graph (n i)} {v : ℕ → ℝ}
  {g : ∀ i, Field (G i)} {R : ∀ i, State (G i) → ℝ} {T : ℕ → Option ℕ}


abbrev Family := ∀ m, Graph m → ℝ → Prop

def FamilyCompact (A : Family) :=
  ∀ n : ℕ → ℕ, ∀ G : ∀ i, Graph (n i), ∀ v : ℕ → ℝ, Tendsto n atTop atTop →
    (∀ i, A (n i) (G i) (v i)) → AllCuts n G v

def FamilyCoercive (A : Family) (c : ℝ) :=
  ∀ᶠ m in atTop, ∀ J : Graph m, ∀ z : ℝ, A m J z →
    ∀ g, Legal J g → c * E J (fun _ => z) g ≤ K J (fun _ => z) g

theorem coercive_of_compact (A : Family)
    (hv : ∀ m J z, A m J z → DegreeLE J d ∧ 0 < z ∧ z ≤ 1.05)
    (hc : FamilyCompact A) :
    ∃ c : ℝ, 0 < c ∧ FamilyCoercive A c := by
  let C (i : ℕ) := ((i:ℝ)+1)⁻¹
  by_contra! h
  have hh (i : ℕ) : ∃ m : ℕ, i ≤ m ∧ ∃ J : Graph m, ∃ z, A m J z ∧
      ∃ g, Legal J g ∧ E J (fun _ => z) g = 1 ∧ K J (fun _ => z) g < C i := by
    have h' := h (C i) (by unfold C;positivity)
    unfold FamilyCoercive at h'
    rw [eventually_atTop] at h'
    push_neg at h'
    obtain ⟨m,hm,J,z,hA,g,hg,hK⟩ := h' i
    exact ⟨m,hm,J,z,hA,unit_witness J (hv m J z hA).2.1 hg hK⟩
  choose n hn G v hA g hg hE hK using hh
  have hn' : Tendsto n atTop atTop := tendsto_atTop_mono hn tendsto_id
  have ht : Tendsto C atTop (𝓝 0) :=
    (tendsto_atTop_mono (f:=fun i : ℕ => (i:ℝ)) (g:=fun i : ℕ => (i:ℝ)+1)
      (fun _ => le_add_of_nonneg_right zero_le_one) tendsto_natCast_atTop_atTop).inv_tendsto_atTop
  have hunit : Closing.UnitAngular n G v g := by
    apply unit_of_small_K (d:=d) hn' (Eventually.of_forall fun i => hv _ _ _ (hA i))
    filter_upwards [ht.eventually (ge_mem_nhds zero_lt_one)] with i hi
    exact ⟨hg i,hE i,(hK i).le.trans hi⟩
  obtain ⟨b,hb,hb'⟩ := (hc n G v hn' hA).full hunit
  obtain ⟨i,hi,hi'⟩ := (hb'.and (ht.eventually (gt_mem_nhds hb))).exists
  exact not_le_of_gt ((hK i).trans hi') hi
end
end Transition.Bridge

#print axioms Transition.Bridge.coercive_of_compact