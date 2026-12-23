import Transition.LayerTerms
import Transition.FourColor

namespace Transition
noncomputable section
open Classical Finset Real
variable {n d : ℕ}

theorem layerTerm_sum (S B : Finset (Fin n)) (σ : Bool) (w : ℝ) (p : Pairing n d) :
    layerTerm S B σ w p =
      ∑ T ∈ S.powerset, if layerAdmissible S T B σ p then w^T.card else 0 := by
  have hp (T : Finset (Fin n)) (hT : T ⊆ S) :
      (∀ x : Stub n d, x.1 ∈ T → (p.val x).1 ∉ B) ↔ T ⊆ remaining S B p := by
    constructor
    · intro h i hi
      exact mem_filter.mpr ⟨hT hi, fun k => h (i,k) hi⟩
    · intro h x hx
      obtain ⟨i,k⟩ := x
      exact (mem_filter.mp (h hx)).2 k
  by_cases ha : noInternalPairs S p ∧ (σ = true → noInternalPairs B p)
  · rw [layerTerm,if_pos ha]
    have hsum : (∑ T ∈ S.powerset, if layerAdmissible S T B σ p then w^T.card else 0) =
        ∑ T ∈ (remaining S B p).powerset, w^T.card := by
      rw [← sum_filter]
      congr 1
      ext T
      have hsub : remaining S B p ⊆ S := filter_subset _ _
      simp only [mem_filter,mem_powerset]
      constructor
      · rintro ⟨ht,h⟩
        exact (hp T ht).mp h.2.1
      · intro h
        exact ⟨h.trans hsub,ha.1,(hp T (h.trans hsub)).mpr h,ha.2⟩
    rw [hsum]
    simpa only [prod_const] using
      (prod_one_add (f := fun _ => w) (remaining S B p))
  · rw [layerTerm, if_neg ha]
    symm
    exact sum_eq_zero fun T _ => if_neg fun h => ha ⟨h.1,h.2.2⟩

set_option maxHeartbeats 1000000 in
theorem layer_term_expectation (S B : Finset (Fin n)) (hSB : Disjoint S B) (σ : Bool)
    {w : ℝ} (hw : 0 ≤ w) (hn : 0 < n) (hd : 0 < d) (he : Even (n*d)) :
    (∑ p : Pairing n d, layerTerm S B σ w p) / Fintype.card (Pairing n d) ≤
      ((n:ℝ)*d+1)^4 *
        Real.exp (-((S.card:ℝ)^2 + (if σ then (B.card:ℝ)^2 else 0)) / (2*N n d)) *
        (1+w*Real.exp (-(B.card:ℝ)/N n d))^S.card := by
  let C := ((n:ℝ)*d+1)^4 *
    Real.exp (-((S.card:ℝ)^2 + (if σ then (B.card:ℝ)^2 else 0)) / (2*N n d))
  let t := Real.exp (-(B.card:ℝ)/N n d)
  have hsum :
      (∑ p : Pairing n d, layerTerm S B σ w p) / Fintype.card (Pairing n d) =
        ∑ T ∈ S.powerset, w^T.card * uniformFunctionPairingProb n d (layerAdmissible S T B σ) := by
    simp only [layerTerm_sum]
    rw [sum_comm, sum_div]
    apply sum_congr rfl
    intro T _
    unfold uniformFunctionPairingProb
    rw [← sum_filter, sum_const, nsmul_eq_mul, mul_comm _ (w^T.card),mul_div_assoc]
  rw [hsum]
  have hpow : (1+w*t)^S.card = ∑ T ∈ S.powerset, (w*t)^T.card := by
    simpa only [prod_const] using (prod_one_add (f := fun _ => w*t) S)
  change _ ≤ C*(1+w*t)^S.card
  rw [hpow,mul_sum]
  apply sum_le_sum
  intro T hT
  refine (mul_le_mul_of_nonneg_left
    (four_color_exponential S T B (mem_powerset.mp hT) hSB σ hn hd he) (pow_nonneg hw _)).trans_eq ?_
  unfold t
  rw [mul_pow, ← Real.exp_nat_mul]
  have h : -((S.card:ℝ)^2 + 2*T.card*B.card + (if σ then (B.card:ℝ)^2 else 0))/
        (2*((n:ℝ)/d)) =
      -((S.card:ℝ)^2 + (if σ then (B.card:ℝ)^2 else 0))/(2*N n d) +
        T.card * (-(B.card:ℝ)/N n d) := by
    unfold N
    ring
  rw [h,Real.exp_add]
  unfold C
  ring

set_option maxHeartbeats 800000 in
theorem layer_mass_expectation (σ : Bool) (m i : ℕ) {w : ℝ} (hw : 0 ≤ w)
    (hn : 0 < n) (hd : 0 < d) (he : Even (n*d)) :
    (∑ p : Pairing n d, pairingLayerMass σ m i w p) / Fintype.card (Pairing n d) ≤
      (((n.choose m:ℕ):ℝ)*(n.choose i)) *
        (((n:ℝ)*d+1)^4 *
          Real.exp (-((m:ℝ)^2 + (if σ then (i:ℝ)^2 else 0))/(2*N n d)) *
          (1+w*Real.exp (-(i:ℝ)/N n d))^m) := by
  let C := ((n:ℝ)*d+1)^4 * Real.exp (-((m:ℝ)^2 + (if σ then (i:ℝ)^2 else 0))/(2*N n d)) *
    (1+w*Real.exp (-(i:ℝ)/N n d))^m
  have hc : 0 ≤ C := by dsimp [C]; positivity
  have hcard : (layerPairs n m i).card ≤ n.choose m * n.choose i := by
    refine (card_filter_le _ _).trans_eq ?_
    simp [card_product,card_powersetCard]
  unfold pairingLayerMass
  rw [sum_comm, sum_div]
  calc
    _ ≤ ∑ _ ∈ layerPairs n m i, C := by
      apply sum_le_sum
      intro x hx
      obtain ⟨h,hSB⟩ := mem_filter.mp hx
      obtain ⟨hm,hi⟩ := mem_product.mp h
      have ht := layer_term_expectation x.1 x.2 hSB σ hw hn hd he
      rw [(mem_powersetCard.mp hm).2,(mem_powersetCard.mp hi).2] at ht
      exact ht
    _ ≤ _ := by
      rw [sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) hc

end
end Transition
