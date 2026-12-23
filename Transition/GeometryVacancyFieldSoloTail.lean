import Transition.GeometryVacancyFieldSolo
namespace Transition.Field
noncomputable section
open Real P8Hardcore Finset Classical Filter Vacancy
variable {C l β : ℝ} {n d : ℕ} {G : Graph n} {H : Finset (Fin n)} {p : Fin n → ℝ}

open scoped Topology

def controlled (d : ℕ) (β : ℝ) (G : Graph n) (H : Finset (Fin n)) (u : Fin n → ℝ) :=
  (SoloHits G H).filter (fun i => |row G u i| ≤ √(soloError d β))

theorem solo_rate (hβ : 0 < β) :
    Tendsto (fun d => √(soloError d β)) atTop (𝓝 0) := by
  simpa [soloError] using ((neg_power_limit (by positivity : 0 < β/1000)).const_mul (8:ℝ)).sqrt

theorem solo_tail (w : Wide d β) (hn : 0 < n)
    (hr : ∀ i, (G.neighborSet i).ncard = d)
    (hc : CriticalCut 1000 (gamma d β) d G)
    (hx : UniqueExpansion (β/100) d n G)
    (hH : (H.card:ℝ) ≤ 2*(y d β*N n d))
    {p₀ : ℝ} {u v : Fin n → ℝ}
    (hp : 0 ≤ p₀) (hp' : d*p₀ ≤ 2*L d)
    (hv : ∀ i, 0 ≤ v i ∧ v i ≤ |u i|+2*p₀)
    (hu : ∀ i, |u i| ≤ 2*v i) (hv' : ∀ i, v i ≤ 2*power d (-β))
    (hE : ∑ i, u i^2/v i ≤ 100*L d*H.card) :
    (0.9-√(soloError d β))*d*H.card ≤ ((controlled d β G H u).card:ℝ) := by
  have r := w.toReady
  have hh : (H.card:ℝ) ≤ 3*n*power d (-1-β/100) := by
    refine hH.trans ?_
    unfold y N power
    rw [sub_eq_add_neg,rpow_add r.hp,rpow_neg_one]
    simp only [div_eq_mul_inv]
    have hp : 0 ≤ (n:ℝ)*((d:ℝ)⁻¹)*((d:ℝ)^(-(β/100))) := by positivity
    simp only [div_eq_mul_inv] at hp
    linarith only [hp]
  let U := SoloHits G H
  let S := controlled d β G H u
  let Z := U \ S
  have hU := hx H hh
  have hs : S ⊆ U := filter_subset _ _
  have hz : Z ⊆ U := sdiff_subset
  have h₀ := solo_concentration w hn hr hc hH U hU hp hp' hv hu hv' hE
  have h₁ : (Z.card:ℝ)*√(soloError d β) ≤ soloError d β*U.card := by
    rw [← nsmul_eq_mul,← sum_const]
    refine le_trans (sum_le_sum ?_) ((sum_le_sum_of_subset_of_nonneg hz
      (fun i _ _ => abs_nonneg (row G u i))).trans h₀)
    intro i hi
    exact le_of_not_gt fun h => (mem_sdiff.mp hi).2 (mem_filter.mpr ⟨hz hi,h.le⟩)
  have h₂ : 0 < soloError d β := mul_pos (by norm_num) (rpow_pos_of_pos r.hp _)
  have h₃ : (Z.card:ℝ) ≤ √(soloError d β)*U.card := by
    apply le_of_mul_le_mul_right _ (sqrt_pos.mpr h₂)
    rw [mul_right_comm,← sq,sq_sqrt h₂.le]
    exact h₁
  have h₄ : (Z.card:ℝ)+S.card = U.card := by
    exact_mod_cast card_sdiff_add_card_eq_card hs
  change 0.9*d*H.card ≤ (U.card:ℝ) at hU
  change _ ≤ (S.card:ℝ)
  rcases le_total (√(soloError d β)) 1 with h|h
  · linarith only [h₃,h₄,mul_le_mul_of_nonneg_left hU (sub_nonneg.mpr h),
      mul_nonneg (sqrt_nonneg (soloError d β)) (by positivity : 0 ≤ (d:ℝ)*H.card)]
  · exact (mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg (by linarith : 0.9-√(soloError d β) ≤ 0) (Nat.cast_nonneg _))
      (Nat.cast_nonneg _)).trans (Nat.cast_nonneg _)
end
end Transition.Field
#print axioms Transition.Field.solo_rate
#print axioms Transition.Field.solo_tail

