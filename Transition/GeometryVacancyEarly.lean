import Transition.GeometryVacancyLowerHit
import Transition.GeometryVacancyComparison

namespace Transition.Vacancy
noncomputable section
open P8Hardcore Real Finset Classical Filter
variable {n d : ℕ} {G : Graph n} {H Y : Finset (Fin n)} {w : Fin n → ℝ} {β : ℝ}

theorem cap_first (r : Ready d β) (n : ℕ) :
    5*N n d*L d*power d β ≤ cap d β*n := by
  unfold cap power
  rw [rpow_add r.hp,rpow_neg r.hp.le,rpow_one,N,div_eq_mul_inv]
  have hl : 0 < L d := by linarith [r.hL]
  linarith only [(by positivity : 0 ≤ (n:ℝ)*L d*(d:ℝ)⁻¹*(d:ℝ)^β)]

theorem first_total (r : Ready d β) (hys : y d β ≤ 0.01)
    (hn : 0 < n) (hG : ∀ i, (G.neighborSet i).ncard = d) (he : allEvents d β n G)
    (hs : (H.card:ℝ) ≤ 5*N n d*L d*power d β)
    (hw : ∀ i, 0 ≤ w i ∧ w i ≤ 0.514) (hsw : ∀ i ∉ H, w i = 0)
    (hB : mass d w ≤ 0.986*L d) :
    power d (-0.99) ≤ total G H w 1/n := by
  have hcap := hs.trans (cap_first r n)
  obtain ⟨hH,hH'⟩ := size_small r r.pos.le le_rfl hn hcap
  have hx := (slot_ranges r.hd hG hH hH' ∅ hw).1
  have hl := expected_lower r r.pos.le le_rfl hn hcap hw hsw (by linarith [r.hL]) hx
  have hh := (low_total r hys hn hG he hcap hw hsw hB).2
  have hh₁ : 0.9*expected G d H w ≤ total G H (rounded d ∘ w) 1 := by
    unfold expected
    linarith only [(abs_le.mp hh).1]
  obtain ⟨_,ht,_,hp,_⟩ := sums_transfer r hG hw zero_le_one H ∅
  have h₁ : power d (-0.99) ≤ 0.1*exp (-mass d w) := by
    refine (rpow_le_rpow_of_exponent_le r.one
      (by norm_num : (-0.99:ℝ) ≤ -0.988)).trans ((low_gap r hB).trans ?_)
    exact mul_le_mul_of_nonneg_right (by linarith) (exp_nonneg _)
  apply (le_div_iff₀ (by positivity : 0 < (n:ℝ))).mpr
  linarith only [hh₁,hl,ht,mul_le_mul_of_nonneg_right r.negligible hp,
    mul_le_mul_of_nonneg_right r.negligible
      (by positivity : 0 ≤ (n:ℝ)*exp (-mass d w)),
    mul_le_mul_of_nonneg_right h₁ (Nat.cast_nonneg (α:=ℝ) n),
    (by positivity : 0 ≤ (n:ℝ)*exp (-mass d w)),hp]

theorem first_hits (r : Ready d β) (hys : y d β ≤ 0.01)
    (hn : 0 < n) (hG : ∀ i, (G.neighborSet i).ncard = d) (he : allEvents d β n G)
    (hs : (H.card:ℝ) ≤ 5*N n d*L d*power d β)
    (hw : ∀ i, 0 ≤ w i ∧ w i ≤ 0.514) (hsw : ∀ i ∉ H, w i = 0)
    (hB : mass d w ≤ 0.986*L d) (hn' : 1 ≤ y d β^2*N n d)
    (hY : Y.card = ⌊y d β*N n d⌋₊) (hy : Y ⊆ H)
    (hout : ∀ i ∈ Y, 0.9*d ≤ (d:ℝ)-degreeInto G H i) :
    0.25*y d β*total G H w 1 ≤ tested G H Y w 1 := by
  have hcap := hs.trans (cap_first r n)
  obtain ⟨hH,hH'⟩ := size_small r r.pos.le le_rfl hn hcap
  obtain ⟨hx,hv,hv'⟩ := slot_ranges r.hd hG hH hH' Y hw
  have hB' : mass d w ≤ 1.1*L d := by linarith [r.hL]
  have h₁ := slot_lower r r.pos.le le_rfl hn hcap hw hsw hB' hx
  have h₂ := (slot_close r r.pos.le le_rfl hn hcap hw hsw hB' hx).2.1
  have hh := hit_small r hys hn' hH hY hy hw hout hv (by linarith) (sub_le_self _ hx) hv'
  have h₃ : 0.25*exp (-mass d w) ≤ (1-slotMass G d H w)^d :=
    (mul_le_mul_of_nonneg_right (by linarith [r.negligible] : 0.25 ≤ 1-2*tiny d β)
      (exp_nonneg _)).trans h₁
  have hy' : 0 < y d β := rpow_pos_of_pos r.hp _
  have hg : power d (-0.988) ≤ hitMean d (1-slotMass G d H w) (slotHits G d H Y w) := by
    refine (low_gap r hB).trans (le_trans ?_ hh)
    linarith only [mul_le_mul_of_nonneg_left h₃ hy'.le]
  have ht := relative_tested r he hcap hw hsw hy hg
  have hz := (low_total r hys hn hG he hcap hw hsw hB).2
  rw [← mul_div_assoc] at ht hz
  obtain ⟨hu,_,hw',_⟩ := sums_transfer r hG hw zero_le_one H Y
  refine relative_arithmetic r.ht.le r.negligible ?_ hy'.le hz hu ht ?_ hw'
  · exact mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (hv.trans hv') _)
  · linarith only [mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg (α:=ℝ) (n-H.card))]

end
end Transition.Vacancy
#print axioms Transition.Vacancy.first_total
#print axioms Transition.Vacancy.first_hits
