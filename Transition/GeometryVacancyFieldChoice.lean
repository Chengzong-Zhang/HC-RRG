import Transition.GeometryVacancyFieldRates
import Transition.GeometryVacancyInternal
import Transition.GeometryVacancyTests
namespace Transition.Field
noncomputable section
open P8Hardcore Real Finset Classical Filter Vacancy
variable {n d : ℕ} {β : ℝ} {G : Graph n} {H : Finset (Fin n)}

theorem select_hits {f : Fin n → ℝ} {u v : ℝ} (hu : 0 < u)
    (hv : 0 ≤ v) (hf : ∀ i, 0 ≤ f i) (hb : ∑ i ∈ H, f i ≤ v*u)
    {S : Finset (Fin n)} (hs : S ⊆ H) (hh : 2*v < S.card) :
    ∃ Y ⊆ S, Y.card = ⌊v⌋₊ ∧ ∀ i ∈ Y, f i ≤ u := by
  let X := S.filter (fun i => f i ≤ u)
  let Z := S \ X
  have hz : Z ⊆ S := sdiff_subset
  have h₁ : (Z.card:ℝ)*u ≤ ∑ i ∈ H, f i := by
    rw [← nsmul_eq_mul,← sum_const]
    refine le_trans (sum_le_sum ?_) (sum_le_sum_of_subset_of_nonneg
      (hz.trans hs) (fun i _ _ => hf i))
    intro i hi
    exact le_of_not_gt (fun h => (mem_sdiff.mp hi).2
      (mem_filter.mpr ⟨hz hi,h.le⟩))
  have h₂ := le_of_mul_le_mul_right (h₁.trans hb) hu
  have h₃ : (Z.card:ℝ)+X.card = S.card := by
    exact_mod_cast card_sdiff_add_card_eq_card (show X ⊆ S from filter_subset _ _)
  have h₄ : ⌊v⌋₊ ≤ X.card := Nat.cast_le (α:=ℝ) |>.mp (by linarith [Nat.floor_le hv])
  obtain ⟨Y,hY,hc⟩ := exists_subset_card_eq h₄
  exact ⟨Y,hY.trans (filter_subset _ _),hc,fun i hi => (mem_filter.mp (hY hi)).2⟩

theorem middle_selection (w : Wide d β) (hn : 0 < n)
    (hc : CriticalCut 1000 (1/2) d G) (hH : (H.card:ℝ) ≤ 10*N n d*L d)
    {S : Finset (Fin n)} (hs : S ⊆ H) (hh : 2*(y d β*N n d) < S.card) :
    ∃ Y ⊆ S, Y.card = ⌊y d β*N n d⌋₊ ∧
      ∀ i ∈ Y, (1-y d β)*d ≤ (d:ℝ)-degreeInto G H i := by
  have r := w.toReady
  have hL : 0 < L d := by linarith [r.hL]
  have hp : 0 < y d β := rpow_pos_of_pos r.hp _
  have hd := r.hp
  have hN : 0 < N n d := by unfold N; positivity
  have h₀ : 41000*L d^2 ≤ y d β*y d β*d := by
    have h := w.budget (show 0+β/1000 ≤ -(β/100)+ -(β/100)+1 by
      linarith [r.small])
    rw [show power d 0 = 1 from rpow_zero _] at h
    have he : y d β*y d β*d = power d (-(β/100)+ -(β/100)+1) := by
      unfold y power
      rw [rpow_add hd,rpow_add hd,rpow_one]
    rw [he]
    linarith only [h,sq_nonneg (L d)]
  have h₁ : (∑ i ∈ H, (degreeInto G H i:ℝ)) ≤ (y d β*N n d)*(y d β*d) := by
    rw [← expand_cut_sum]
    refine (internal_cut r.hd hn hL.le hc hH).trans ?_
    refine le_trans (le_of_eq ?_) ((mul_le_mul_of_nonneg_left h₀ hN.le).trans_eq ?_)
    · unfold N
      ring
    · ring
  obtain ⟨Y,hY,hcard,hdeg⟩ := select_hits (by positivity) (by positivity)
    (fun i => Nat.cast_nonneg (degreeInto G H i)) h₁ hs hh
  exact ⟨Y,hY,hcard,fun i hi => by linarith only [hdeg i hi]⟩

end
end Transition.Field
#print axioms Transition.Field.middle_selection

