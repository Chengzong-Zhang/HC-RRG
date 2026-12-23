import Transition.SmallActivityCharge
import Transition.SmallActivityGeometric
namespace Transition.Local
open P8Hardcore Finset
noncomputable section
open Classical
set_option maxHeartbeats 700000
variable {n d k : ℕ} {q β : ℝ} (G : Graph n)

theorem average_charge (hd : 1 ≤ d) (hG : DegreeLE G d) (hk : k ≤ n)
    (hb : 0 ≤ β) (hb' : β ≤ 1) (h : (k:ℝ) ≤ β*n)
    (hq : 0 < q) (hbq : β ≤ q^2/(4*(d:ℝ)^2)) (i : Fin n) :
    (∑ B ∈ layer n k, charge G q B i) ≤ (layer n k).card * (8:ℝ) := by
  unfold charge
  rw [sum_comm]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (layer_geometric (n+1)) (Nat.cast_nonneg _))
  rw [mul_sum]
  apply sum_le_sum
  intro t _
  rw [sum_comm]
  have hh (A) (hA : A ∈ family G i t) := count_payment hk hb hb' h
    (mem_powersetCard.mp (mem_filter.mp hA).1).2 hq
  refine (sum_le_sum hh).trans ?_
  rw [sum_const,nsmul_eq_mul,mul_left_comm]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  have he : ((family G i t).card:ℝ) ≤ (d:ℝ)^(2*(t-1)) := by
    exact_mod_cast family_count G hG i t
  exact (mul_le_mul_of_nonneg_right he (mul_nonneg (pow_nonneg hb _) (cost_nonneg hq _))).trans
    (component_geometric hd hq hb hbq t)

theorem average_loss (hd : 1 ≤ d) (hG : DegreeLE G d) (hk : k ≤ n)
    (hb : 0 ≤ β) (hb' : β ≤ 1) (h : (k:ℝ) ≤ β*n)
    (hq : 0 < q) (hbq : β ≤ q^2/(4*(d:ℝ)^2))
    (u : Fin n → ℝ) (f : State G → ℝ) {a : ℝ}
    (ha : 0 < a) (ha' : a ≤ 1) (hq' : q ≤ a/(1+1.05))
    (hu : ∀ i, a ≤ u i ∧ u i ≤ 1.05) :
    layerMean (blockLoss G (hardCore G u) f) k ≤ 8 * birthEnergy G u f := by
  have hp (i) := ha.trans_le (hu i).1
  have hl : 0 < ((layer n k).card:ℝ) := by
    rw [layer,card_powersetCard,card_univ,Fintype.card_fin]
    exact_mod_cast Nat.choose_pos hk
  have hB (B : Finset (Fin n)) :
      blockLoss G (hardCore G u) f B ≤ ∑ i, charge G q B i * siteCost G u f i :=
    (loss_charge G u f ha ha' hq hq' hu B).trans
      (sum_le_sum_of_subset_of_nonneg (subset_univ B) (fun i _ _ =>
        mul_nonneg (charge_nonneg G hq B i) (siteCost_nonneg G u f hp i)))
  unfold layerMean
  rw [div_le_iff₀ hl,← sum_siteCost G u f hp]
  refine (sum_le_sum (s:=layer n k) (fun B _ => hB B)).trans ?_
  rw [sum_comm,mul_sum,sum_mul]
  apply sum_le_sum
  intro i _
  rw [← sum_mul]
  exact (mul_le_mul_of_nonneg_right (average_charge G hd hG hk hb hb' h hq hbq i)
    (siteCost_nonneg G u f hp i)).trans_eq (by ring)

end
end Transition.Local
#print axioms Transition.Local.average_loss
