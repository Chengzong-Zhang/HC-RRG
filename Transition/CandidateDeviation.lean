import Transition.PairingCondition
import Transition.ExposureGroups
import Transition.ExposureUniform
import P8Hardcore.AvailableSitesPairing

namespace Transition
noncomputable section
open Classical Finset
variable {n d : ℕ}

theorem noInternalPairs_iff_disjoint (B : Finset (Fin n)) (p : Pairing n d) :
    noInternalPairs B p ↔ Disjoint (P8Hardcore.Pairing.occupiedLabels B)
      (P8Hardcore.Pairing.partnerSet (pairingEquiv n d p) (P8Hardcore.Pairing.occupiedLabels B)) := by
  simp only [Finset.disjoint_left, P8Hardcore.Pairing.partnerSet, P8Hardcore.Pairing.occupiedLabels,
    mem_image, mem_product, mem_univ, and_true, pairingEquiv_apply]
  constructor
  · rintro h _ hy ⟨x,hx,rfl⟩
    exact h x hx hy
  · intro h x hx hy
    exact h hy ⟨x,hx,rfl⟩

theorem untouched_eq_pairing_count (S B : Finset (Fin n)) (p : Pairing n d) :
    ((untouched B (observe S B true p)).card : ℝ) =
    P8Hardcore.Pairing.outsideUntouched B
      (P8Hardcore.Pairing.partnerSet (pairingEquiv n d p) (P8Hardcore.Pairing.occupiedLabels B)) := by
  rw [untouched_eq, P8Hardcore.Pairing.outsideUntouched, ← sum_boole]
  apply sum_congr rfl
  intro i _
  congr 1
  apply propext
  refine and_congr_right fun _ => forall_congr' fun a => not_congr ?_
  simp only [P8Hardcore.Pairing.partnerSet, P8Hardcore.Pairing.occupiedLabels, mem_image,
    mem_product, mem_univ, and_true, pairingEquiv_apply]
  exact ⟨fun h => ⟨p.val (i,a),h,p.property.1 _⟩, fun ⟨x,hx,he⟩ => by
    rw [← he, p.property.1]
    exact hx⟩

/-- Probability of an independent exterior set with too few untouched
vertices in the first exposure, before requiring independence of S. -/
theorem first_exposure_failure (S B : Finset (Fin n)) (hn : 0 < n) (hd : 0 < d)
    (hB : 2 * B.card ≤ n) {z : ℝ} (hz : 0 < z) :
    let v := (n:ℝ) * P8Hardcore.Pairing.vacancyFraction d ((B.card:ℝ)/n)
    uniformFunctionPairingProb n d (fun p =>
      noInternalPairs B p ∧ z < v - (untouched B (observe S B true p)).card) ≤
        2 * ((n:ℝ)*d+1) * Real.exp (-(z^2/(4*(v+z)))) := by
  let v := (n:ℝ) * P8Hardcore.Pairing.vacancyFraction d ((B.card:ℝ)/n)
  refine le_trans ?_ (P8Hardcore.Pairing.fixed_support_available_tail B hn hd hB z hz)
  rw [P8Hardcore.Pairing.uniformPairingProb_eq_card, Nat.card_eq_fintype_card,
    Nat.card_eq_fintype_card, Fintype.card_subtype]
  unfold uniformFunctionPairingProb
  rw [pairing_card]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  apply Nat.cast_le.mpr
  apply card_le_card_of_injOn (pairingEquiv n d)
  · intro p hp
    simp only [mem_filter,mem_univ,true_and] at hp ⊢
    obtain ⟨hB', hz'⟩ := hp
    refine ⟨(noInternalPairs_iff_disjoint B p).mp hB', ?_⟩
    rw [← untouched_eq_pairing_count S B p]
    exact hz'.trans_le (by simpa only [neg_sub] using
      (neg_le_abs ((untouched B (observe S B true p)).card - v)))
  · exact (pairingEquiv n d).injective.injOn

theorem candidate_card_ge_untouched_sub (S B : Finset (Fin n)) (p : Pairing n d) :
    (untouched B (observe S B true p)).card - S.card ≤
      (candidateVertices S B true p).card := by
  simp only [candidateVertices, if_pos rfl]
  exact le_card_sdiff _ _

end
end Transition
