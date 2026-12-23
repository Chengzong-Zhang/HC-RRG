import Transition.GeometryVacancyFineHitNorm
import Transition.GeometryVacancyFineRare
import Transition.GeometryVacancyFineHitSpec
namespace Transition.Field.Fine.Hit
noncomputable section
open Real Finset Classical Filter Vacancy P8Hardcore
variable {n d : ℕ} {C : Type} [Fintype C]
variable {M A v δ : ℝ} {G : SimpleGraph (Fin n)} {H Y : Finset (Fin n)}

variable {w : Fin n → ℝ}

def Claim (d n : ℕ) (G : Graph n) :=
  Sparse.Exceptional d n G ∧
  ∀ (H Y : Finset (Fin n)) (w : Fin n → ℝ),
    (H.card:ℝ) ≤ 2*N n d*L d^4 → Y ⊆ H → (d:ℝ)*Y.card ≤ 3*L d*n →
    (∀ i, 0 ≤ w i ∧ w i ≤ 0.5002) → (∀ i ∉ H, w i = 0) →
    0.9999992*L d ≤ Vacancy.mass d w → Vacancy.mass d w ≤ 3*L d →
    Scores d G H Y w

theorem claim_whp (r : Large d) : WithHighProbabilityDegree d (Claim d) := by
  have h₁ := critical_cut_whp r.hl r.pos (by norm_num : (0:ℝ) < 1/2) (by norm_num)
  have h₂ := joint_event (Sparse.exceptional_whp r.pos (by linarith [r.hL]))
    (joint_event (event_whp r) h₁)
  intro ε hε
  obtain ⟨m,hm⟩ := h₂ ε hε
  refine ⟨m,fun n hn he hd => (hm n hn he hd).trans ?_⟩
  unfold uniformProb
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  apply Nat.cast_le.mpr
  refine card_le_card (fun G hG => ?_)
  simp only [mem_filter] at hG ⊢
  obtain ⟨_,hs,hg,hc⟩ := hG
  exact ⟨mem_univ _,hs,fun _ _ _ h₀ h₁ h₂ h₃ h₄ h₅ h₆ =>
    scores r (r.pos.trans hd) G.property hc h₀ h₁ h₂ h₃ h₄ h₅ h₆ hg⟩

theorem semantic_bridge (r : Large d) (hn : 0 < n)
    (hlog : 3*log (L d) ≤ 0.1*L d)
    (hc : Claim d n G) : HitSemantic d n G := by
  unfold HitSemantic
  intro l hits
  have hp : 0 < (n:ℝ) := by positivity
  have hd := r.hp
  have hex (T : Finset (Fin n)) (ht : 1.9992*l ≤ d*(T.card:ℝ)/n)
      (ht' : d*(T.card:ℝ)/n ≤ 3*l) :
      ((univ.filter fun i => i ∉ T ∧ hits T i < 0.36*l).card:ℝ) ≤ l^4*n/d := by
    have h : (T.card:ℝ)/N n d = d*(T.card:ℝ)/n := by unfold N; field_simp; ring
    have he : hits T = Sparse.degree G T := by
      funext i
      simp only [hits,Sparse.degree,adjacencyEntry,sum_boole]
    rw [he,show l^4*n/d = L d^4*N n d by unfold l N L; ring]
    exact hc.1 T (by rw [h]; exact ht) (by rw [h]; exact ht')
  refine ⟨hex,?_⟩
  intro p hw H T ht hhigh w a hs ht' hlo hu raw' z
  have he (i) (hi : i ∈ H) : w i = p i := if_pos hi
  have hs' : (H.card:ℝ) ≤ 2*N n d*L d^4 := hs.trans_eq (by unfold N; change 2*n*l^4/d = 2*((n:ℝ)/d)*l^4; ring)
  have hw' (i) : 0 ≤ w i ∧ w i ≤ 0.5002 := by
    by_cases hi : i ∈ H
    · rw [he i hi]; exact hw i
    · norm_num [w,hi]
  have ha : a = Vacancy.mass d w := by unfold a Vacancy.mass; ring
  have ha' : 0.9999992*L d ≤ Vacancy.mass d w := by
    rw [← ha]
    rw [show (0.9999992:ℝ)=1-8*0.0000001 by norm_num]; exact hlo
  have hu' : Vacancy.mass d w ≤ 1.1*L d := by rw [← ha]; change _ ≤ L d+3*log (L d) at hu; linarith
  have ht'' : d*(T.card:ℝ)/n ≤ 3*l := by
    have hb : 0.498*(T.card:ℝ) ≤ ∑ i, w i := by
      refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (subset_univ T) (fun i _ _ => (hw' i).1))
      rw [mul_comm,← nsmul_eq_mul,← sum_const]
      exact sum_le_sum (fun i hi => (hhigh i hi).le.trans_eq (he i (ht hi)).symm)
    apply (div_le_iff₀ hp).mpr
    unfold Vacancy.mass at hu'
    rw [div_mul_eq_mul_div,div_le_iff₀ hp] at hu'
    change _ ≤ 3*L d*n
    linarith only [mul_le_mul_of_nonneg_left hb hd.le,hu',mul_nonneg (zero_le_one.trans r.hl) hp.le]
  have all (Y) (hy : Y ⊆ H) (hy' : d*(Y.card:ℝ)/n ≤ 3*l) :=
    hc.2 H Y w hs' hy ((div_le_iff₀ hp).mp hy') hw' (fun i hi => if_neg hi)
      ha' (by linarith [r.hl])
  have h0 := all ∅ (empty_subset _) (by simp; change 0 ≤ L d; linarith [r.hl])
  rw [ha]
  refine ⟨hex T ht' ht'',h0.1,h0.2.1,?_⟩
  intro Y hy hy'
  have hocc : d*((∑ i ∈ Y, (1-p i))/n) = unoccupied d Y w := by
    have he' : (∑ i ∈ Y, (1-p i)) = ∑ i ∈ Y, (1-w i) :=
      sum_congr rfl (fun i hi => by rw [he i (hy hi)])
    rw [he',unoccupied]
    ring
  rw [hocc]
  exact (all Y hy hy').2.2

end
end Transition.Field.Fine.Hit
#print axioms Transition.Field.Fine.Hit.semantic_bridge
#print axioms Transition.Field.Fine.Hit.claim_whp


