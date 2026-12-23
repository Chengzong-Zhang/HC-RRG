import Transition.SmallActivityAverage
namespace Transition.Local
open P8Hardcore Finset Real Filter SimpleGraph
open scoped Sym2
noncomputable section
open Classical
set_option maxHeartbeats 850000
variable {n d : ℕ}

theorem cycle_edge (G : Graph n) (hn : 0 < n) (hs : SingleCycle G) :
    ∃ i j, (G.deleteEdges {s(i,j)}).IsAcyclic := by
  rcases hs with h | h
  · let i : Fin n := ⟨0,hn⟩
    have he : G.deleteEdges {s(i,i)} = G := by
      ext a b
      refine ⟨fun hh => (deleteEdges_adj.mp hh).1,fun hh => deleteEdges_adj.mpr ⟨hh,?_⟩⟩
      simp only [Set.mem_singleton_iff,Sym2.eq_iff]
      rintro (⟨rfl,e⟩|⟨rfl,e⟩) <;> exact hh.ne e.symm
    exact ⟨i,i,he.symm ▸ h⟩
  · exact h

theorem local_fin {a : ℝ} (hd : 3 ≤ d) (ha : 0 < a) (ha' : a ≤ 1) :
    ∃ D : ℝ, 0 < D ∧ ∀ n : ℕ, ∀ G : Graph n, DegreeLE G d → SingleCycle G →
      ∀ u : Fin n → ℝ, (∀ i, a ≤ u i ∧ u i ≤ 1.05) → ClassicalLSI G u D := by
  let q := lowerQ d a
  have hq : 0 < q := lowerQ_pos d ha
  have hq' : q ≤ 1 := (lowerQ_le d ha).trans
    ((div_le_iff₀ (by norm_num : (0:ℝ) < 1+1.05)).mpr (by linarith))
  let β := q^2/(4*(d:ℝ)^2)
  let α := β/2
  have hd' : (3:ℝ) ≤ d := by exact_mod_cast hd
  have hb : 0 < β := by unfold β; positivity
  have hb' : β ≤ 1 := (div_le_iff₀ (by positivity : (0:ℝ) < 4*(d:ℝ)^2)).mpr (by nlinarith)
  have hα : 0 < α := by unfold α; positivity
  obtain ⟨C,hC,hh⟩ := block_input d hd a ha ha' α hα
    (show α < β by unfold α; linarith)
  obtain ⟨N,hN⟩ := eventually_atTop.1
    (hh.and ((tendsto_natCast_atTop_atTop (R:=ℝ)).eventually (eventually_gt_atTop (1/α))))
  let R := ∑ k ∈ range (N+1), componentCost q k
  have hr : 0 ≤ R := sum_nonneg fun _ _ => cost_nonneg hq _
  refine ⟨C*8+R,by positivity,?_⟩
  intro n G hG hs u hu f
  have hp (i) := ha.trans_le (hu i).1
  have he := birthEnergy_nonneg G u hp f
  by_cases hn : N ≤ n
  · obtain ⟨h1,h2⟩ := hN n hn
    have hl : 1 < α*n := by rw [mul_comm α]; exact (div_lt_iff₀ hα).mp h2
    have hn' : 0 < n := Nat.cast_pos.mp (pos_of_mul_pos_right (zero_lt_one.trans hl) hα.le)
    have hk : ⌈α*n⌉₊ ≤ n := Nat.ceil_le.mpr (mul_le_of_le_one_left
      (Nat.cast_nonneg _) (by unfold α; linarith))
    have hk' : (⌈α*n⌉₊:ℝ) ≤ β*n := by
      refine (Nat.ceil_lt_add_one (show 0 ≤ α*n by positivity)).le.trans ?_
      unfold α at hl ⊢
      linarith only [hl]
    have hblock := h1 G hG (cycle_edge G hn' hs) u hu f
    have havg := average_loss G (by omega : 1 ≤ d) hG hk hb.le hb' hk' hq
      (show β ≤ q^2/(4*(d:ℝ)^2) from le_rfl) u f ha ha' (lowerQ_le d ha) hu
    have hphi := congrArg (fun T => @phiEnt _ T (hardCore G u) (fun X => (f X)^2))
      (Small.stateFintype_eq G)
    refine hphi.symm.trans_le (hblock.trans ((mul_le_mul_of_nonneg_left havg hC.le).trans ?_))
    linarith only [mul_nonneg hr he]
  · have hle : componentCost q n ≤ R :=
      single_le_sum (f:=componentCost q) (fun _ _ => cost_nonneg hq _) (mem_range.mpr (by omega))
    have hc := component_lsi G u d ha ha' hu f
    rw [Fintype.card_fin] at hc
    exact hc.trans (mul_le_mul_of_nonneg_right (hle.trans (le_add_of_nonneg_left (by positivity))) he)

end
end Transition.Local
#print axioms Transition.Local.local_fin
