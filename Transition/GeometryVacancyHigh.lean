import Transition.GeometryVacancyTransfer
import Transition.GeometryVacancyInternal

namespace Transition.Vacancy
noncomputable section
open P8Hardcore Real Finset Classical Filter
variable {n d : ℕ} {G : Graph n} {H Y : Finset (Fin n)} {w : Fin n → ℝ} {β : ℝ}

theorem high_count (hd : 0 < d) (hL : 1 ≤ L d) (hu : β ≤ 0.001)
    (hG : ∀ i, (G.neighborSet i).ncard = d) (he : allEvents d β n G)
    (hs : (H.card:ℝ) ≤ cap d 0*n)
    (hw : ∀ i, 0 ≤ w i ∧ w i ≤ 0.514) (hsw : ∀ i ∉ H, w i = 0)
    (hx : 0.98*L d ≤ d*slotMass G d H w) :
    (graphExcess G H w (trunc d β):ℝ) ≤ L d^2*N n d := by
  have hh := he.2.2 H hs (paint d H ∅ w) (paint_blank H ∅ w)
  unfold countControl at hh
  dsimp only at hh
  rw [moment_weight hd H ∅ w hw hsw,paint_weight hd H ∅ w hw hsw] at hh
  have hM : 0 ≤ trunc d β := by unfold trunc power; positivity
  have hm := (div_le_div_of_nonneg_right (high_moment hd hL hx) (sq_nonneg (trunc d β))).trans
    (rare_moment hd hu)
  refine (Nat.cast_le.mpr (monotone_sums hd hG hw hM H ∅).2.2.2).trans
    ((hh hm).trans_eq ?_)
  unfold N
  ring

theorem high_total (hd : 0 < d) (hL : 1 ≤ L d) (hu : β ≤ 0.001)
    (he : allEvents d β n G)
    (hs : (H.card:ℝ) ≤ cap d 0*n)
    (hw : ∀ i, 0 ≤ w i ∧ w i ≤ 0.514) (hsw : ∀ i ∉ H, w i = 0)
    (hx : 0.98*L d ≤ d*slotMass G d H w)
    (hG : ∀ i, (G.neighborSet i).ncard = d) :
    |total G H (rounded d ∘ w) (trunc d β) -
      ((n-H.card:ℕ):ℝ)*(1-slotMass G d H w)^d| ≤
        ((n-H.card:ℕ):ℝ)*(2*error d β) := by
  have hh := he.2.1.1 H hs (paint d H ∅ w) (paint_blank H ∅ w)
  unfold productControl at hh
  have hc : Fintype.card (Outside H) = n-H.card := by
    unfold Outside
    rw [Fintype.card_subtype_compl (· ∈ H),Fintype.card_coe,Fintype.card_fin]
  dsimp only at hh
  rw [moment_weight hd H ∅ w hw hsw,total_eq hd hG hw hsw ∅,total_reference hd ∅ hw hsw,hc] at hh
  refine (hh (high_moment hd hL hx)).trans ?_
  exact mul_le_mul_of_nonneg_left (by linarith only [bias_small hd hu]) (Nat.cast_nonneg _)

theorem high_tested (hd : 0 < d) (hL : 1 ≤ L d) (hu : β ≤ 0.001)
    (he : allEvents d β n G)
    (hs : (H.card:ℝ) ≤ cap d 0*n)
    (hw : ∀ i, 0 ≤ w i ∧ w i ≤ 0.514) (hsw : ∀ i ∉ H, w i = 0)
    (hx : 0.98*L d ≤ d*slotMass G d H w) (hy : Y ⊆ H) :
    |tested G H Y (rounded d ∘ w) (trunc d β) -
      ((n-H.card:ℕ):ℝ)*hitMean d (1-slotMass G d H w) (slotHits G d H Y w)| ≤
        ((n-H.card:ℕ):ℝ)*(2*error d β) := by
  have hh := he.2.1.2 H hs (paint d H Y w) (paint_blank H Y w)
  unfold productControl at hh
  have hc : Fintype.card (Outside H) = n-H.card := by
    unfold Outside
    rw [Fintype.card_subtype_compl (· ∈ H),Fintype.card_coe,Fintype.card_fin]
  dsimp only at hh
  rw [moment_weight hd H Y w hw hsw,tested_eq hd hy hw hsw,tested_reference hd hy hw hsw,hc] at hh
  refine (hh (high_moment hd hL hx)).trans ?_
  exact mul_le_mul_of_nonneg_left (by linarith only [bias_small hd hu]) (Nat.cast_nonneg _)

end
end Transition.Vacancy
#print axioms Transition.Vacancy.high_count
#print axioms Transition.Vacancy.high_total
#print axioms Transition.Vacancy.high_tested

