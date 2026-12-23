import Transition.SmallActivityLSI
import Transition.SmallActivityGeneral
namespace Transition.Small
open P8Hardcore Finset Real Filter
noncomputable section
open Classical
set_option maxHeartbeats 600000
theorem entropy_bridge {n : ℕ} (G : Graph n) (z : ℝ) (g : State G → ℝ) :
    entropySq G z g = @finiteEntropy _ (stateFintype G) (law G z) (fun X => g X ^ 2) :=
  congrArg (fun S => @finiteEntropy _ S (law G z) (fun X => g X ^ 2)) (stateFintype_eq G)

attribute [local instance high] stateFintype
variable {n d : ℕ} (G : Graph n) {z C : ℝ}

theorem initial_entropy (hz : 0 < z) (X : State G) :
    Real.log ((law G z X)⁻¹) ≤ Real.log ((1+z) / min 1 z) * n := by
  have hZ := partition_pos G (fun _ => z) (fun _ => hz.le)
  have hlog := Real.log_le_log hZ (partition_le_power G z hz.le)
  rw [Real.log_pow,Fintype.card_fin] at hlog
  have hc : (X.val.card : ℝ) ≤ n := by
    simpa using (Nat.cast_le (α:=ℝ)).mpr (card_le_univ X.val)
  have hm : 0 < min 1 z := lt_min zero_lt_one hz
  have hneg := Real.log_nonpos hm.le (min_le_left _ _)
  have hl := Real.log_le_log hm (min_le_right (1:ℝ) z)
  rw [Real.log_inv,law,hardCore,show weight G (fun _ => z) X = z ^ X.val.card by simp [weight],
    Real.log_div (pow_ne_zero _ hz.ne') hZ.ne',Real.log_pow,Real.log_div (by positivity) hm.ne']
  linarith only [hlog,mul_le_mul_of_nonpos_right hc hneg,
    mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg X.val.card : (0:ℝ) ≤ X.val.card)]

theorem lsi_tensor (hz : 0 < z) (hc : 1 ≤ C)
    (hlsi : ∀ g, entropySq G z g ≤ C * birthEnergy G (fun _ => z) g) :
    EntropyTensorizes G z (C*(1+z)) := by
  refine tensor_of_lsi G hz (zero_lt_one.trans_le hc) ?_
  intro g
  have he := entropy_bridge G z g
  exact he.ge.trans (hlsi g)

def timeCost (d : ℕ) (C : ℝ) : ℝ := C * 3 * (2 * (1+Real.log (6*d)) + 5)

theorem lsi_first [Nonempty (Fin n)] (hd : 0 < d) (hz : 0 < z)
    (hzl : 1/(2*d:ℝ) ≤ z) (hzu : z ≤ 2)
    (hc : 1 ≤ C) (hlsi : ∀ g, entropySq G z g ≤ C * birthEnergy G (fun _ => z) g)
    {ε : ℝ} (he : 0 < ε) (he' : ε ≤ 1/2) :
    ∃ t, First G z ε t ∧ (t:ℝ) ≤ timeCost d C * n * Real.log (n/ε) := by
  let B := 1 + Real.log (6*d)
  have hd1 : (1:ℝ) ≤ d := by exact_mod_cast hd
  have hn1 : (1:ℝ) ≤ n := by
    have h := Fintype.card_pos (α:=Fin n)
    rw [Fintype.card_fin] at h
    exact_mod_cast h
  have hb : 1 ≤ B := le_add_of_nonneg_right (Real.log_nonneg (by linarith))
  have hi (X : State G) : Real.log ((law G z X)⁻¹) ≤ B * Fintype.card (Fin n) := by
    rw [Fintype.card_fin]
    refine (initial_entropy G hz X).trans (mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg n))
    have hm : 1/(2*d:ℝ) ≤ min 1 z :=
      le_min ((div_le_one (by positivity)).mpr (by linarith)) hzl
    have hm' := (div_le_iff₀ (by positivity : (0:ℝ) < 2*d)).mp hm
    have hr : (1+z)/min 1 z ≤ 6*d := (div_le_iff₀ (lt_min zero_lt_one hz)).mpr (by linarith)
    exact (Real.log_le_log (div_pos (by positivity) (lt_min zero_lt_one hz)) hr).trans
      (le_add_of_nonneg_left zero_le_one)
  have hcc : 1 ≤ C*(1+z) := one_le_mul_of_one_le_of_one_le hc (by linarith)
  obtain ⟨t,ht,hit⟩ := heatBath_near_linear_of_tensorization G z hz _ B hcc hb
    (lsi_tensor G hz hc hlsi) hi ε he he'
  have hex : ∃ u, Hit (law G z) (heatBath G z) ε u := ⟨t,hit⟩
  refine ⟨Nat.find hex, (first_bridge G z ε _).mpr
    ⟨Nat.find_spec hex,fun _ h => Nat.find_min hex h⟩, ?_⟩
  rw [Fintype.card_fin] at ht
  have hl := Real.log_nonneg ((one_le_div he).mpr (by linarith : ε ≤ (n:ℝ)))
  refine (Nat.cast_le.mpr (Nat.find_min' hex hit)).trans (ht.trans ?_)
  unfold timeCost
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (show 1+z ≤ (3:ℝ) by linarith)
      (zero_le_one.trans hc)) (by linarith : (0:ℝ) ≤ 2 * B + 5)) (Nat.cast_nonneg _)) hl

end
end Transition.Small
