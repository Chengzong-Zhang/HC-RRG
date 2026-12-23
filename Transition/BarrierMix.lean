import Transition.BarrierKernel

namespace Transition
noncomputable section
open Classical P8Hardcore Real Filter Set MeasureTheory
open scoped Topology
attribute [local instance high] Small.stateFintype

variable {n d : ℕ} [Nonempty (Fin n)] (G : Graph n)

theorem no_zero_hit {z : ℝ} : ¬ Hit (law G z) (heatBath G z) (1/4) 0 := by
  intro ht
  let i : Fin n := Classical.choice inferInstance
  let X := emptyState G
  have hi : Available G X i := by
    simp [Available,X,emptyState,SimpleGraph.isIndepSet_iff,Set.pairwise_singleton]
  let Y := insertState G X i hi
  have hn : Y ≠ X := by
    intro h
    have he := congrArg Subtype.val h
    simp [Y,X,insertState,emptyState] at he
  have ha : totalVariation (pointMass X) (law G z) ≤ 1/4 := ht X
  have hb : totalVariation (pointMass Y) (law G z) ≤ 1/4 := ht Y
  have he : totalVariation (law G z) (pointMass Y) = totalVariation (pointMass Y) (law G z) := by
    unfold totalVariation
    congr 1
    exact Finset.sum_congr rfl fun _ _ => abs_sub_comm _ _
  have hh := tv_triangle (pointMass X) (law G z) (pointMass Y)
  rw [he,tv_pointMass _ (probability_pointMass X) Y,pointMass,if_neg hn.symm] at hh
  linarith

theorem mixing_from_gap_general {z : ℝ} (hz : 1 ≤ z) :
    ∃ t, First G z (1/4) t ∧ 0 < t ∧
      Real.log t ≤ Real.log (1/gap G z) + Real.log n + Real.log (4*(z+2)) := by
  have hn : (1:ℝ) ≤ n := by exact_mod_cast ((Fin.pos_iff_nonempty (n := n)).mpr inferInstance)
  have hn' : 0 < (n:ℝ) := by linarith
  have hp := zero_lt_one.trans_le hz
  obtain ⟨hm,hk,hr,_⟩ := thermal G hp
  have hg := gap_positive_general G hp
  have hgu := gap_upper_general G hp (Classical.choice inferInstance)
  rw [Fintype.card_fin] at hgu
  have hu' := hgu.trans (div_le_self zero_le_one hn)
  have hmin (x : State G) : 1/(1+z)^n ≤ hardCore G (fun _ => z) x := by
    have h1 := BarrierKernel.partition_le_independent_product G hp.le
    rw [Fintype.card_fin] at h1
    have hw : 1 ≤ weight G (fun _ => z) x := by
      simp only [weight, Finset.prod_const]
      exact one_le_pow₀ hz
    exact div_le_div₀ (zero_le_one.trans hw) hw (partition_pos G _ fun _ => hp.le) h1
  obtain ⟨t,ht,hit⟩ := BarrierKernel.kernelMixesBy_of_gapAtLeast hm hk hr hg hu'
    (one_le_pow₀ (show 1 ≤ 1+z by linarith) : 1 ≤ (1+z)^n) hmin
    (BarrierKernel.heatBath_operator G z hp) (gap_poincare_all G hp) (1/4)
      (by norm_num) (by norm_num)
  have hex : ∃ u, Hit (law G z) (heatBath G z) (1/4) u := ⟨t,hit⟩
  have hf := (Small.first_bridge G z _ _).mpr
    ⟨Nat.find_spec hex,fun _ h => Nat.find_min hex h⟩
  have hpos : 0 < Nat.find hex := Nat.pos_of_ne_zero (fun h =>
    no_zero_hit G (z := z) (by simpa only [h] using Nat.find_spec hex))
  refine ⟨_,hf,hpos,?_⟩
  have hle := (Nat.cast_le.mpr (Nat.find_min' hex hit)).trans ht
  rw [Real.log_pow,show (1:ℝ)/(1/4)=4 by norm_num] at hle
  have hlog := Real.log_le_sub_one_of_pos (by positivity : 0 < 1+z)
  have h4 : Real.log 4 ≤ 2 := by
    rw [show (4:ℝ)=2*2 by norm_num,Real.log_mul (by norm_num) (by norm_num)]
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
  rw [Small.gap_bridge]
  have hC : 0 < 4*(z+2) := by linarith
  have he : (Nat.find hex : ℝ) ≤ (1 / spectralGap (law G z) (heatBath G z)) * n * (4*(z+2)) := by
    refine hle.trans ?_
    have ht' := mul_le_mul_of_nonneg_left
      (show (n:ℝ) * Real.log (1+z) + Real.log 4 ≤ n*(z+2) by
        nlinarith [mul_le_mul_of_nonneg_left hlog hn'.le])
      (div_nonneg (by norm_num : (0:ℝ)≤4) hg.le)
    convert ht' using 1 <;> ring
  have hp' : 0 < spectralGap (law G z) (heatBath G z) := hg
  have he' := Real.log_le_log (Nat.cast_pos.mpr hpos) he
  rwa [Real.log_mul (by positivity) hC.ne',Real.log_mul (by positivity) hn'.ne'] at he'

theorem mixing_from_gap {z : ℝ} (hz : 1 ≤ z) (hu : z ≤ 1.05) :
    ∃ t, First G z (1/4) t ∧ 0 < t ∧
      Real.log t ≤ Real.log (1/gap G z) + Real.log n + 4 := by
  obtain ⟨t,ht,hp,hlog⟩ := mixing_from_gap_general G hz
  have h4 : Real.log 4 ≤ 2 := by
    rw [show (4:ℝ)=2*2 by norm_num,Real.log_mul (by norm_num) (by norm_num)]
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
  have hC := Real.log_le_log (show 0 < 4*(z+2) by linarith) (show 4*(z+2) ≤ 4*4 by linarith)
  have h16 : Real.log (4*4) ≤ 4 := by
    rw [Real.log_mul (by norm_num) (by norm_num)]
    linarith only [h4]
  exact ⟨t,ht,hp,by linarith only [hlog,hC,h16]⟩

end
end Transition
