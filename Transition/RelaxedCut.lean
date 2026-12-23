import Transition.RelaxedBasin
import Transition.ExitIndicator
import Transition.Clock

namespace Transition.Relaxed
open P8Hardcore Finset Transition.ExitPath
noncomputable section
open Classical
variable {V : Type} [Fintype V] (G : SimpleGraph V) (S : State G) {z : ℝ}

def basin (j : ℕ) (X : State G) := (X.val \ S.val).card ≤ j
def rim (j : ℕ) (X : State G) := (X.val \ S.val).card = j

theorem basin_boundary [Nonempty V] (hz : 0 < z) (j : ℕ) :
    Boundary (heatBath G z) (basin G S j) (rim G S j) := by
  rw [← bath_eq_heatBath G hz]
  intro X Y hx hy hp
  obtain ⟨i,hi⟩ := LiteralExit.erasure G _ (fun _ => hz) X Y (fun e => hy (e ▸ hx)) hp
  have h : Y.val \ S.val ⊆ insert i (X.val \ S.val) := by
    intro k hk
    obtain ⟨hy',hs⟩ := mem_sdiff.mp hk
    by_cases he : k = i
    · exact mem_insert.mpr (Or.inl he)
    have hk' : k ∈ Y.val.erase i := mem_erase.mpr ⟨he,hy'⟩
    rw [← hi] at hk'
    exact mem_insert.mpr (Or.inr (mem_sdiff.mpr ⟨mem_of_mem_erase hk',hs⟩))
  have hh := (card_le_card h).trans (card_insert_le _ _)
  unfold basin at hx hy
  unfold rim
  omega

theorem W_order (hz : 0 < z) (j : ℕ) : W G S true j z ≤ W G S false j z := by
  refine sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ => by positivity
  intro B hb
  obtain ⟨_,hc,hd,_⟩ := mem_filter.mp hb
  exact mem_filter.mpr ⟨mem_univ _,hc,hd,by simp⟩

theorem rim_eq (hz : 0 < z) (j : ℕ) :
    mass (hardCore G (fun _ => z)) (rim G S j) =
    W G S true j z * ((1+z)^S.val.card / partition G (fun _ => z)) := by
  rw [W_layer G S true G (base_rule G S) j (by positivity : 0 < 1+z),
    ← mul_div_assoc,div_mul_cancel₀ _ (by positivity),layerWeight,sum_div]
  unfold rim
  exact mass_filter _ _

theorem basin_lower (hz : 0 < z) (j : ℕ) :
    (1+z)^S.val.card / partition G (fun _ => z) ≤
      mass (hardCore G (fun _ => z)) (basin G S j) := by
  unfold basin
  rw [basin_sum G S j hz]
  have h : 1 ≤ ∑ i ∈ range (j+1), W G S true i z := by
    rw [← W_zero G S true z]
    exact single_le_sum (f:=fun i => W G S true i z)
      (fun i _ => W_nonneg G S true i hz.le) (mem_range.mpr (Nat.succ_pos _))
  exact div_le_div_of_nonneg_right (le_mul_of_one_le_left (by positivity) h)
    (partition_pos _ _ fun _ => hz.le).le

theorem rim_ratio (hz : 0 < z) (j : ℕ) :
    mass (hardCore G (fun _ => z)) (rim G S j) ≤
      W G S false j z * mass (hardCore G (fun _ => z)) (basin G S j) := by
  have hp := partition_pos G (fun _ => z) (fun _ => hz.le)
  rw [rim_eq G S hz j]
  exact mul_le_mul (W_order G S hz j) (basin_lower G S hz j) (by positivity)
    (W_nonneg G S false j hz.le)

theorem basin_positive (hz : 0 < z) (j : ℕ) :
    0 < mass (hardCore G (fun _ => z)) (basin G S j) :=
  (div_pos (by positivity) (partition_pos G (fun _ => z) (fun _ => hz.le))).trans_le
    (basin_lower G S hz j)

variable [Nonempty V]

theorem basin_gap (hz : 0 < z) (j : ℕ)
    (hsmall : mass (hardCore G (fun _ => z)) (basin G S j) ≤ 1/2) :
    spectralGap (hardCore G (fun _ => z)) (heatBath G z) ≤ 2 * W G S false j z := by
  obtain ⟨hμ,hk,_,hs⟩ := thermal G hz
  apply gap_of_exit hμ hk hs (flag_bool (basin G S j)) _ _ (W_nonneg G S false j hz.le)
  · rw [mean_flag]
    exact (exit_flag hk hμ (basin_boundary G S hz j)).trans (rim_ratio G S hz j)
  · rw [mean_flag]
    exact basin_positive G S hz j
  · rwa [mean_flag]

theorem basin_worst (hz : 0 < z) (j t : ℕ) :
    ∃ X : State G, basin G S j X ∧
      1 - mass (hardCore G (fun _ => z)) (basin G S j) - t * W G S false j z ≤
        totalVariation ((evolve (heatBath G z))^[t] (pointMass X)) (hardCore G (fun _ => z)) := by
  obtain ⟨hμ,hk,_,hs⟩ := thermal G hz
  obtain ⟨X,hx,hh⟩ := worst_of_boundary hk hμ hs (basin_boundary G S hz j)
    (basin_positive G S hz j) t
  refine ⟨X,hx,le_trans (sub_le_sub_left ?_ _) hh⟩
  rw [div_le_iff₀ (basin_positive G S hz j),mul_assoc]
  exact mul_le_mul_of_nonneg_left (rim_ratio G S hz j) (Nat.cast_nonneg t)
end
end Transition.Relaxed
