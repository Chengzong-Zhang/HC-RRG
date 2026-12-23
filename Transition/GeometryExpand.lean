import Transition.GeometryExpandGraph
import Transition.GeometryCritical

namespace Transition
open Real Filter Finset P8Hardcore
open scoped Topology
noncomputable section
open Classical

def UniqueExpansion (η : ℝ) (d n : ℕ) (G : Graph n) :=
  ∀ S : Finset (Fin n), (S.card:ℝ) ≤ 3*n*power d (-1-η) →
    0.9*d*S.card ≤ ((SoloHits G S).card:ℝ)

theorem expand_deterministic {η : ℝ} {d n : ℕ} {G : Graph n}
    (hr : ∀ v, (G.neighborSet v).ncard = d) (hn : 0 < n) (hd : 0 < d)
    (hl : 990*L d ≤ 0.01*d) (hc : SmallCut d n G) (he : NoDenseCross d n G)
    (hb : ∀ n k : ℕ, 0 < n → 0 < k → (k:ℝ) ≤ 3*n*power d (-1-η) →
      1000 ≤ expandTilt n d k) : UniqueExpansion η d n G := by
  intro S hsize
  by_cases hk : 0 < S.card
  · have ht := hb n S.card hn hk hsize
    have hN : (S.card:ℝ) ≤ N n d := by
      have hh := Real.one_le_exp_iff.mpr (by linarith : 0 ≤ expandTilt n d S.card)
      unfold expandTilt at hh
      rw [Real.exp_log (by positivity),one_le_div (by positivity : 0 < (d:ℝ)*S.card)] at hh
      exact (le_div_iff₀ (by positivity : 0 < (d:ℝ))).mpr (by rw [mul_comm]; exact hh)
    have hinner := (hc S hN).trans (mul_le_mul_of_nonneg_right hl (Nat.cast_nonneg _))
    have hdis : Disjoint S (ExternalHits G S) :=
      disjoint_left.mpr (fun _ hs h => (mem_filter.mp h).2.1 hs)
    by_contra! hbad
    have hsmall : ((ExternalHits G S).card:ℝ) ≤ 0.95*d*S.card := by
      linarith only [expand_external_count hr S,hbad]
    linarith only [he S _ hdis hk ht hsmall,expand_cut_exact hr S,hinner]
  · rw [Nat.eq_zero_of_le_zero (le_of_not_gt hk),Nat.cast_zero,mul_zero]
    positivity

/-- R2 lines 1405–1418. Every exterior vertex counted here has exactly
one neighbor in the set, hence contributes exactly one edge. -/
theorem unique_expansion_whp {η : ℝ} (hη : 0 < η) :
    ∀ᶠ d : ℕ in atTop, WithHighProbabilityDegree d (UniqueExpansion η d) := by
  filter_upwards [large_degree,eventually_ge_atTop 10000,expandTilt_large hη,
    (log_power_small (by norm_num : (0:ℝ)<1)).eventually
      (gt_mem_nhds (by norm_num : (0:ℝ)<0.00001))] with d hd hd' hb hs
  have hl : 990*L d ≤ 0.01*d := by
    change L d*power d (-1) < 0.00001 at hs
    rw [power,Real.rpow_neg_one,← div_eq_mul_inv] at hs
    have hdp : (0:ℝ)<d := Nat.cast_pos.mpr hd.1
    linarith only [(div_lt_iff₀ hdp).mp hs,hdp]
  have hL : 1 ≤ L d := by linarith [hd.2]
  have hw : WithHighProbabilityDegree d (fun n G =>
      (∀ v, (G.neighborSet v).ncard = d) → UniqueExpansion η d n G) :=
    whp_pair (cut_small_whp hd.1 hL) (expand_whp hd')
      (fun _ hn _ hc he hr => expand_deterministic hr (hd.1.trans hn) hd.1 hl hc he hb)
  intro ε hε
  obtain ⟨m,hm⟩ := hw ε hε
  refine ⟨m,fun n hn he hdn => (hm n hn he hdn).trans ?_⟩
  unfold uniformProb
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  apply Nat.cast_le.mpr
  apply card_le_card
  intro G hG
  simp only [mem_filter,mem_univ,true_and] at hG ⊢
  exact hG G.property

end
end Transition
#print axioms Transition.unique_expansion_whp
