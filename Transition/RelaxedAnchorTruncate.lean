import Transition.RelaxedAnchorUniform
import Transition.RelaxedAnchorCoarse
namespace Transition.Relaxed
open Real Filter Finset
noncomputable section
open Classical
variable {n d m b : ℕ} {a C : ℝ}

theorem switch_sublinear (ha : 0 < a) (hC : 0 < C) :
    ∀ᶠ n : ℕ in atTop, C*Real.sqrt ((n:ℝ)*Real.log n) ≤ a*n := by
  have h : Tendsto (fun n : ℕ => Real.log n/n) atTop (nhds 0) :=
    Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_gt_atTop (0:ℕ),h.eventually (gt_mem_nhds
    (by positivity : 0 < (a/C)^2))] with n hn hh
  have hh' := (div_lt_iff₀ (by positivity : 0 < (n:ℝ))).mp hh
  rw [mul_comm C,← le_div_iff₀ hC,Real.sqrt_le_iff]
  refine ⟨by positivity,?_⟩
  refine (mul_le_mul_of_nonneg_left hh'.le (Nat.cast_nonneg _)).trans_eq ?_
  ring

def separated (G : P8Hardcore.Graph n) (b : ℕ) : Prop :=
  ∃ S U : P8Hardcore.State G, S.val.card = b ∧ U.val.card = b ∧ 20*(S.val ∩ U.val).card < b

theorem truncated_set (q : SimpleFunctionPairing n d) (p : Pairing n d) (B : Finset (Fin n))
    (he : ∀ i : Stub n d, i.1 ∉ B → q.val.val i = p.val i)
    (S : Finset (Fin n)) (hs : noInternalPairs S p) (hh : b+B.card ≤ S.card) :
    ∃ T : P8Hardcore.State (graphOfPairing q).val, T.val ⊆ S ∧ T.val.card = b := by
  have hb : b ≤ (S \ B).card := by
    have ha := card_le_card (show S ⊆ (S \ B) ∪ B by intro i hi; simp [hi])
    have h := card_union_le (S \ B) B
    omega
  obtain ⟨T,hT,ht⟩ := exists_subset_card_eq hb
  refine ⟨⟨T,(noInternalPairs_graph q T).mp ?_⟩,hT.trans sdiff_subset,ht⟩
  intro i hi hj
  obtain ⟨hx,hy⟩ := mem_sdiff.mp (hT hi)
  rw [he i hy] at hj
  exact hs i hx (mem_sdiff.mp (hT hj)).1

theorem trim_both (q : SimpleFunctionPairing n d)
    (h : twoReach (fun _ _ => True) m 0 q.val)
    (hh : (b:ℝ)+4*(switchRadius d 0 * Real.sqrt ((n:ℝ)*Real.log n)) ≤ m)
    (ho : 40*((m:ℝ)/n)^2*n < b) :
    separated (graphOfPairing q).val b := by
  obtain ⟨k,hk,p,⟨S,U,hs,hu,⟨hi,_⟩,⟨hj,_⟩,hX⟩,_,B,hB,hb⟩ := h
  have hB' : (B.card:ℝ) ≤ 4*k := by exact_mod_cast hB
  have hc : b+B.card ≤ m := by exact_mod_cast (show (b:ℝ)+B.card ≤ m by linarith)
  obtain ⟨T,hT,h₁⟩ := truncated_set q p B hb S hi (hc.trans hs.ge)
  obtain ⟨V,hV,h₂⟩ := truncated_set q p B hb U hj (hc.trans hu.ge)
  refine ⟨T,V,h₁,h₂,?_⟩
  have h₃ := card_le_card (inter_subset_inter hT hV)
  have h₄ : 20*(S ∩ U).card < b := by
    exact_mod_cast (show 20*((S ∩ U).card:ℝ) < b by linarith)
  omega
end
end Transition.Relaxed
