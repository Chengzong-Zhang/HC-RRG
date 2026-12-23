import Transition.RelaxedRepel
import Transition.RelaxedIndependence

namespace Transition.Relaxed
open Real Finset Filter P8Hardcore
noncomputable section
open Classical
variable {n d k : ℕ} {s : ℝ}

theorem as_card (E : Transition.Pairing n d → Prop) :
    uniformFunctionPairingProb n d E =
      (Nat.card {p : Transition.Pairing n d // E p}:ℝ)/Nat.card (Transition.Pairing n d) := by
  rw [uniformFunctionPairingProb,Nat.card_eq_fintype_card,Nat.card_eq_fintype_card,
    Fintype.card_subtype E]

theorem avoid_stubs (S : Finset (Fin n)) (hn : 0 < n) (hd : 0 < d) :
    uniformFunctionPairingProb n d (noInternalPairs S) ≤
      exp (1 - (S.card:ℝ)^2*d/(2*n)) := by
  let U : Finset (Stub n d) := S ×ˢ univ
  let e : {p : Transition.Pairing n d // noInternalPairs S p} ≃
      P8Hardcore.Pairing.Avoiders U := (pairingEquiv n d).subtypeEquiv (by
    intro p
    simp only [P8Hardcore.Pairing.avoids,U,mem_product,mem_univ,and_true,pairingEquiv_apply]
    rfl)
  rw [as_card,Nat.card_congr e,Nat.card_congr (pairingEquiv n d)]
  have hm : 0 < (n:ℝ)*d := by positivity
  have hU : U.card = S.card*d := by simp [U]
  have h := P8Hardcore.Pairing.avoid_estimate hm _ U hU (by simp)
  by_cases hp : Nat.card (P8Hardcore.Pairing (Stub n d)) = 0
  · rw [hp,Nat.cast_zero,div_zero]; positivity
  rw [div_le_iff₀ (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hp)),mul_comm (exp _)]
  refine h.trans (mul_le_mul_of_nonneg_left (exp_le_exp.mpr ?_) (Nat.cast_nonneg _))
  rw [Nat.cast_mul]
  have he : -((S.card:ℝ)*d*((S.card:ℝ)*d-1))/(2*(n*d:ℝ)) =
      (S.card:ℝ)/(2*n) - (S.card:ℝ)^2*d/(2*n) := by
    field_simp
    ring
  rw [he]
  have hc : (S.card:ℝ) ≤ n := by exact_mod_cast (show S.card ≤ n by simpa using card_le_univ S)
  exact sub_le_sub ((div_le_one (by positivity)).mpr (by linarith)) (le_refl _)

theorem oversized_independent (hn : 0 < n) (hd : 0 < d)
    (hl : 0 < L d) (hs : Scale d s) (hlo : L d ≤ s) :
    uniformFunctionPairingProb n d (oversized d s n) ≤
      exp (1 + -(zeta d/(4*d))*n) := by
  let k := upperIndex n d s
  have ha := union_prob (n:=n) (d:=d) (powersetCard k univ)
    noInternalPairs (q:=exp (1-(k:ℝ)^2*d/(2*n)))
    (fun S hS => by rw [← (mem_powersetCard.mp hS).2]; exact avoid_stubs S hn hd)
  refine le_trans ha ?_
  rw [card_powersetCard,card_univ,Fintype.card_fin]
  have hN : 0 < N n d := by unfold N; positivity
  have hz : 0 < zeta d := by unfold zeta; positivity
  have hk' : (s+zeta d/(2*L d))*N n d ≤ k := by
    rw [show k = ⌊(s+zeta d/(2*L d))*N n d⌋₊+1 from rfl,Nat.cast_add,Nat.cast_one]
    exact (Nat.lt_floor_add_one _).le
  have hk₀ : s*N n d ≤ k := le_trans (mul_le_mul_of_nonneg_right
    (le_add_of_nonneg_right (by positivity)) hN.le) hk'
  refine le_trans (mul_le_mul_of_nonneg_right (binomial_scale hn hd hs hk₀)
    (exp_nonneg _)) ?_
  rw [← exp_add,exp_le_exp]
  have h1 : s+zeta d/(2*L d) ≤ (k:ℝ)*d/n := by
    rw [le_div_iff₀ (by positivity : (0:ℝ)<n)]
    unfold N at hk'
    rw [← mul_div_assoc] at hk'
    exact (div_le_iff₀ (by positivity : (0:ℝ)<d)).mp hk'
  have h2 := mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg (α:=ℝ) k)
  have h3 := mul_le_mul_of_nonneg_right
    ((mul_le_mul_of_nonneg_right hlo hN.le).trans hk₀)
    (by positivity : 0 ≤ zeta d/(2*L d))
  have h4 : L d*N n d*(zeta d/(2*L d)) = 2*(zeta d/(4*d))*n := by
    unfold N
    field_simp
    ring
  rw [h4] at h3
  rw [show (k:ℝ)^2*d/(2*n) = ((k:ℝ)*((k:ℝ)*d/(n:ℝ)))/2 by ring]
  linarith only [h2,h3]

theorem independence_upper_proved : IndependenceUpper := by
  filter_upwards [large_degree] with d hd
  obtain ⟨s,hs,hlo,_⟩ := scale_exists_bounds hd.1 hd.2
  have hL : 0 < L d := by linarith [hd.2]
  have hd' := hd.1
  have hpos : 0 < zeta d/(4*d) := by unfold zeta; positivity
  apply function_pairing_whp d _ (oversized d s)
  · intro n p hf
    apply oversized_witness hs hL p
    intro hh
    apply hf
    intro s' hs'
    rw [scale_unique hd.1 hs' hs]
    exact hh
  · intro ε hε
    filter_upwards [eventually_gt_atTop (0:ℕ),tendsto_natCast_atTop_atTop.eventually
      (eventually_ge_atTop ((1-Real.log ε)/(zeta d/(4*d))))] with n hn h₁ _
    refine le_trans (oversized_independent hn hd' hL hs (by linarith)) ?_
    rw [← Real.le_log_iff_exp_le hε]
    linarith [(div_le_iff₀ hpos).mp h₁]
end
end Transition.Relaxed
