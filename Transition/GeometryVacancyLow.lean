import Transition.GeometryVacancyLarge

namespace Transition.Vacancy
noncomputable section
open P8Hardcore Real Finset Classical Filter
variable {n d : ℕ} {G : Graph n} {H Y : Finset (Fin n)} {w : Fin n → ℝ} {β : ℝ}

theorem slot_close (r : Ready d β) {a : ℝ} (ha : 0 ≤ a) (ha' : a ≤ β)
    (hn : 0 < n) (hs : (H.card:ℝ) ≤ cap d a*n) (hw : ∀ i, 0 ≤ w i ∧ w i ≤ 0.514)
    (hsw : ∀ i ∉ H, w i = 0) (hB : mass d w ≤ 1.1*L d) (hx : 0 ≤ slotMass G d H w) :
    let x := slotMass G d H w
    d*x ≤ mass d w+tiny d β ∧ x ≤ 1/2 ∧ 2*d*x^2 ≤ tiny d β := by
  intro x
  obtain ⟨hH,hH'⟩ := size_small r ha ha' hn hs
  have ht : ((n:ℝ)-H.card)*(d*x) ≤ n*mass d w := (slot_bounds (G:=G) r.hd hH hw hsw).2
  have hc := r.cap_bound ha ha'
  have hL : 0 < L d := by linarith [r.hL]
  have hn' : 0 < (n:ℝ) := by positivity
  have hd' := r.hp
  have hhalf : 0 < (n:ℝ)-H.card := sub_pos.mpr (Nat.cast_lt.mpr hH)
  have h₁ : d*x ≤ 2*L d := by
    apply le_of_mul_le_mul_left _ hhalf
    linarith only [ht,mul_le_mul_of_nonneg_right hB hn'.le,
      mul_le_mul_of_nonneg_right (hs.trans (mul_le_mul_of_nonneg_right
        (hc.2.1.trans r.negligible) hn'.le)) hL.le,mul_pos hn' hL]
  have h₂ : d*x ≤ mass d w+tiny d β := by
    apply le_of_mul_le_mul_left _ hn'
    linarith only [ht,mul_le_mul_of_nonneg_left h₁ (Nat.cast_nonneg (α:=ℝ) H.card),
      mul_le_mul_of_nonneg_right hs hL.le,mul_le_mul_of_nonneg_right hc.2.2 hn'.le,
      mul_pos r.ht hn']
  have h₃ := (div_le_iff₀ hd').mp r.loss
  have h₄ : x ≤ 1/2 := by
    apply le_of_mul_le_mul_left _ hd'
    linarith only [h₁,h₃,mul_le_mul_of_nonneg_right r.negligible hd'.le,hd',
      show L d ≤ L d^2 by nlinarith [r.hL],hL]
  refine ⟨h₂,h₄,?_⟩
  apply le_of_mul_le_mul_right _ hd'
  have h₅ := pow_le_pow_left₀ (mul_nonneg hd'.le (show 0 ≤ x from hx)) h₁ 2
  linarith only [h₃,h₅,sq_nonneg (L d)]

theorem slot_lower (r : Ready d β) {a : ℝ} (ha : 0 ≤ a) (ha' : a ≤ β)
    (hn : 0 < n) (hs : (H.card:ℝ) ≤ cap d a*n) (hw : ∀ i, 0 ≤ w i ∧ w i ≤ 0.514)
    (hsw : ∀ i ∉ H, w i = 0) (hB : mass d w ≤ 1.1*L d) (hx : 0 ≤ slotMass G d H w) :
    (1-2*tiny d β)*exp (-mass d w) ≤ (1-slotMass G d H w)^d := by
  obtain ⟨h₁,h₂,h₃⟩ := slot_close r ha ha' hn hs hw hsw hB hx
  refine (mul_le_mul_of_nonneg_right (one_sub_le_exp_neg (2*tiny d β)) (exp_nonneg _)).trans ?_
  refine le_trans ?_ (product_mean_bounds hx h₂).1
  rw [← exp_add,exp_le_exp]
  linarith only [h₁,h₃]

theorem relative_total (r : Ready d β) (hG : ∀ i, (G.neighborSet i).ncard = d)
    (he : allEvents d β n G)
    (hs : (H.card:ℝ) ≤ cap d β*n)
    (hw : ∀ i, 0 ≤ w i ∧ w i ≤ 0.514) (hsw : ∀ i ∉ H, w i = 0)
    (hx : power d (-0.988) ≤ (1-slotMass G d H w)^d) :
    |total G H (rounded d ∘ w) 1 - ((n-H.card:ℕ):ℝ)*(1-slotMass G d H w)^d| ≤
      ((n-H.card:ℕ):ℝ)*((1-slotMass G d H w)^d/10) := by
  have hh := he.1.1 H hs (paint d H ∅ w) (paint_blank H ∅ w)
  simp only [relativeControl,total_eq r.hd hG hw hsw ∅,total_reference r.hd ∅ hw hsw] at hh
  have hc : Fintype.card (Outside H) = n-H.card := by
    unfold Outside
    rw [Fintype.card_subtype_compl (· ∈ H),Fintype.card_coe,Fintype.card_fin]
  rw [hc] at hh
  exact hh hx

theorem relative_tested (r : Ready d β) (he : allEvents d β n G)
    (hs : (H.card:ℝ) ≤ cap d β*n)
    (hw : ∀ i, 0 ≤ w i ∧ w i ≤ 0.514) (hsw : ∀ i ∉ H, w i = 0)
    (hy : Y ⊆ H)
    (hx : power d (-0.988) ≤ hitMean d (1-slotMass G d H w) (slotHits G d H Y w)) :
    |tested G H Y (rounded d ∘ w) 1 -
      ((n-H.card:ℕ):ℝ)*hitMean d (1-slotMass G d H w) (slotHits G d H Y w)| ≤
      ((n-H.card:ℕ):ℝ)*(hitMean d (1-slotMass G d H w) (slotHits G d H Y w)/10) := by
  have hh := he.1.2 H hs (paint d H Y w) (paint_blank H Y w)
  simp only [relativeControl,tested_eq r.hd hy hw hsw,tested_reference r.hd hy hw hsw] at hh
  have hc : Fintype.card (Outside H) = n-H.card := by
    unfold Outside
    rw [Fintype.card_subtype_compl (· ∈ H),Fintype.card_coe,Fintype.card_fin]
  rw [hc] at hh
  exact hh hx
end
end Transition.Vacancy
#print axioms Transition.Vacancy.slot_lower
