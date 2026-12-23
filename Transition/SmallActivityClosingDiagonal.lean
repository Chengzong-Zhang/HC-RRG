import Transition.SmallActivityClosingUnit
namespace Transition.Closing
open P8Hardcore Finset Real Local Smooth Relative Filter Topology
noncomputable section
open Classical
set_option maxHeartbeats 1100000
variable {d : ℕ} {n : ℕ → ℕ} {G : ∀ i, Graph (n i)} {z α : ℕ → ℝ}
  {f t : ∀ i, State (G i) → ℝ}

theorem diagonal (hd : 3 ≤ d)
    (hn : Tendsto n atTop atTop) (ha : Tendsto α atTop (𝓝 0))
    (hh : RandomMark.Hosts n G)
    (he : ∀ᶠ i in atTop, Euler (G i) (f i) (t i) d (z i) (α i)) :
    let g := fun i => rawField (G i) (z i) (f i)
    UnitAngular n G z g ∧
    ∃ k : ℕ → ℕ, (∀ i, 2 ≤ k i) ∧ Tendsto k atTop atTop ∧
      (∀ᶠ i in atTop, truncF (G i) (z i) (g i) (k i) ≤ (k i:ℝ)⁻¹) ∧
      limsup (fun i => truncF (G i) (z i) (g i) (k i)) atTop ≤ 0 ∧
      liminf (fun i => truncF (G i) (z i) (g i) (k i)) atTop ≤ 0 := by
  intro g
  let F i := truncF (G i) (z i) (g i)
  have hu (m : ℕ) (hm : 2 ≤ m) : ∀ᶠ i in atTop, F i m ≤ (m:ℝ)⁻¹ := by
    have hm' : 1 ≤ m := by omega
    have hp : 0 < (m:ℝ) := Nat.cast_pos.mpr hm'
    filter_upwards [normalized_eq hd he,fixed_upper hd hn ha hh he hm' (inv_pos.mpr hp)]
      with i he' h
    exact (he' m hm').le.trans h
  obtain ⟨k,hk,ht,hk'⟩ := choose_slow F hu
  have hl : ∀ᶠ i in atTop, 1-1.05*(d:ℝ) ≤ F i (k i) := by
    filter_upwards [fixed_lower hd he,normalized_eq hd he] with i h h'
    have hm : 1 ≤ k i := le_trans (by decide : 1 ≤ 2) (hk i)
    exact (h _ hm).trans_eq (h' _ hm).symm
  have hv : Tendsto (fun i => (k i:ℝ)⁻¹) atTop (𝓝 0) :=
    ((tendsto_natCast_atTop_atTop (R:=ℝ)).comp ht).inv_tendsto_atTop
  have hs (β : ℝ) (hβ : 0 < β) : ∀ᶠ i in atTop, F i (k i) ≤ β :=
    (hk'.and (hv.eventually (ge_mem_nhds hβ))).mono fun i h => h.1.trans h.2
  have hb := limsup_zero hl hs
  exact ⟨grad_unit hd hn ha he,k,hk,ht,hk',hb,
    (liminf_le_limsup ⟨1,hs 1 zero_lt_one⟩ ⟨_,hl⟩).trans hb⟩

/-- The finite-radius part of the conclusion of br:compact on a given sequence.
Proving this requires the local-limit hypotheses of Section 14. -/
def CompactAt (n : ℕ → ℕ) (G : ∀ i, Graph (n i)) (z : ℕ → ℝ) :=
  ∀ g : ∀ i, Field (G i), UnitAngular n G z g →
    ∀ k : ℕ → ℕ, Tendsto k atTop atTop →
      ∃ c : ℝ, 0 < c ∧ ∀ᶠ i in atTop, c ≤ truncF (G i) (z i) (g i) (k i)

theorem exclude_of_compact (hd : 3 ≤ d)
    (hn : Tendsto n atTop atTop) (ha : Tendsto α atTop (𝓝 0))
    (hh : RandomMark.Hosts n G) (hc : CompactAt n G z) :
    ¬ ∀ᶠ i in atTop, Euler (G i) (f i) (t i) d (z i) (α i) := by
  intro he
  obtain ⟨hg,k,_,hk,h,_,_⟩ := diagonal hd hn ha hh he
  obtain ⟨c,hc',hl⟩ := hc _ hg k hk
  have hv : Tendsto (fun i => (k i:ℝ)⁻¹) atTop (𝓝 0) :=
    ((tendsto_natCast_atTop_atTop (R:=ℝ)).comp hk).inv_tendsto_atTop
  obtain ⟨i,⟨h1,h2⟩,h3⟩ := ((hl.and h).and (hv.eventually (gt_mem_nhds hc'))).exists
  exact not_le_of_gt h3 (h1.trans h2)
end
end Transition.Closing
#print axioms Transition.Closing.diagonal
#print axioms Transition.Closing.exclude_of_compact