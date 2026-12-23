import Transition.GeometryVacancyFineHitUnround
import Transition.GeometryVacancyFineHitSlot
import Transition.GeometryVacancyFineHitScalar
namespace Transition.Field.Fine.Hit
noncomputable section
open Real Finset Classical Filter Vacancy P8Hardcore
variable {n d : ℕ} {C : Type} [Fintype C]
variable {M A v δ : ℝ} {G : SimpleGraph (Fin n)} {H Y : Finset (Fin n)}

variable {w : Fin n → ℝ}


theorem aggregates (r : Large d) (hn : 0 < n)
    (hG : ∀ i, (G.neighborSet i).ncard = d) (hc : CriticalCut 1000 (1/2) d G)
    (hs : (H.card:ℝ) ≤ 2*N n d*L d^4) (hy : Y ⊆ H) (hy' : (d:ℝ)*Y.card ≤ 3*L d*n)
    (hw : ∀ i, 0 ≤ w i ∧ w i ≤ 0.5002) (hsw : ∀ i ∉ H, w i = 0)
    (ha : 0.9999992*L d ≤ Vacancy.mass d w) (ha' : Vacancy.mass d w ≤ 3*L d)
    (hg : Event d n G) :
    let z := exp (-Vacancy.mass d w)
    n*(z-power d (-1.243)) ≤ obs G H Y w (mean (M₀ d)) ∧
    obs G H Y w (mean (M₀ d)) ≤ n*(z+power d (-1.243)) ∧
    obs G H Y w (square (M₀ d)) ≤ n*power d (-1.492) ∧
    n*(unoccupied d Y w*z-power d (-1.243)) ≤ obs G H Y w (test (M₀ d) (20*L d)) := by
  have hp := Nat.cast_pos (α:=ℝ) |>.mpr hn
  obtain ⟨_,hh,hsmall⟩ := r.size hs
  have hh' : H.card < n := Nat.cast_lt (α:=ℝ) |>.mp (by linarith only [hh,hp])
  have hh'' : 2*H.card ≤ n := by exact_mod_cast (show 2*(H.card:ℝ) ≤ n by linarith only [hh,hp])
  have hw' (i) : 0 ≤ w i ∧ w i ≤ 0.514 := ⟨(hw i).1,by linarith [(hw i).2]⟩
  obtain ⟨hx,hy₀,_⟩ := slot_ranges r.pos hG hh' hh'' Y hw'
  obtain ⟨h₁,h₂,h₃,h₄⟩ := slot_estimate r hn hG hc hs hw' hsw ha'
  obtain ⟨h₅,h₆⟩ := risk r ha h₁
  have he : count H = n-(H.card:ℝ) := by
    unfold count Outside
    rw [Fintype.card_subtype_compl (· ∈ H),Fintype.card_coe,Fintype.card_fin,Nat.cast_sub hh'.le]
  have hc₀ : 0 ≤ count H := Nat.cast_nonneg _
  have hc₁ : count H ≤ n := he.le.trans (sub_le_self _ (Nat.cast_nonneg _))
  have hc₂ : n-count H ≤ n*err d := by
    linarith only [he,hsmall,mul_le_mul_of_nonneg_left r.hl (Nat.cast_nonneg H.card),
      Nat.cast_nonneg (α:=ℝ) H.card]
  have hb : unoccupied d Y w ≤ 3*L d := by
    unfold unoccupied
    rw [div_mul_eq_mul_div,div_le_iff₀ hp]
    refine le_trans (mul_le_mul_of_nonneg_left (sum_le_sum (g:=fun _ => (1:ℝ))
      (fun i _ => sub_le_self _ (hw i).1)) (Nat.cast_nonneg _)) ?_
    rw [sum_const,nsmul_eq_mul,mul_one]
    exact hy'
  have hby := (sub_le_sub_left (r.internal hn hc hs) _).trans (lower_hits r.pos hh' hy hw)
  rw [← he] at hby
  obtain ⟨hu,hv,ht⟩ := scalar (q:=1-slotMass G d H w) r hc₀ hc₁ hc₂ hy₀ hb hby (by linarith only [h₄])
    (sub_le_self _ hx) h₂ h₃ h₆
  have ho := observed r hn hs hy hy' hw hsw h₅ hg
  unfold Observed at ho
  dsimp only at ho
  obtain ⟨ho₁,ho₂,ho₃,ho₄⟩ := ho
  obtain ⟨hr₁,hr₂,hr₃,hr₄⟩ := unround r hG H Y (fun i => ⟨(hw i).1,by linarith [(hw i).2]⟩)
  have hb₁ : 0 ≤ power d (-1.244) := rpow_nonneg r.hp.le _
  have hb₂ : 0 ≤ power d (-1.493) := rpow_nonneg r.hp.le _
  have hq₁ := mul_le_mul_of_nonneg_right hc₁ hb₁
  have hq₂ := mul_le_mul_of_nonneg_right hc₁ hb₂
  have hq₃ := mul_le_mul_of_nonneg_left (pay r).2.1 hp.le
  have hq₄ := mul_le_mul_of_nonneg_left (pay r).2.2 hp.le
  intro z
  unfold z
  exact ⟨by linarith only [hu,ho₁,hr₂,hq₁,hq₃,mul_nonneg hp.le hb₁],
    by linarith only [hv,ho₂,hr₁,hq₁,hq₃,mul_nonneg hp.le hb₁],
    by linarith only [ho₃,hr₄,hq₂,hq₄,mul_nonneg hp.le hb₂],
    by linarith only [ht,ho₄,hr₃,hq₁,hq₃,mul_nonneg hp.le hb₁]⟩

end
end Transition.Field.Fine.Hit
#print axioms Transition.Field.Fine.Hit.aggregates
