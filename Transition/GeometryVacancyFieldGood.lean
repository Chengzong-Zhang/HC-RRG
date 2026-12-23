import Transition.GeometryVacancyFieldChoice
import Transition.GeometryVacancyFieldHits
import Transition.GeometryVacancyFieldGoodBudget
import Transition.GeometryVacancyFieldMiddle

namespace Transition.Field
noncomputable section
open Real P8Hardcore Finset Classical Filter Vacancy
variable {C l β : ℝ} {n d : ℕ} {G : Graph n} {H : Finset (Fin n)} {p : Fin n → ℝ}

def violations (d : ℕ) (β : ℝ) (G : Graph n) (H : Finset (Fin n)) (p : Fin n → ℝ) :=
  H.filter fun i => row G (low (· ∈ H) p) i < (1-p i)*(M d H p-√(y d β))

theorem good (w : Wide d β) (hn : 0 < n) (e : Equations G l p)
    (hc : CriticalCut 1000 (tiny d β) d G) (hcut : CriticalCut 1000 (1/2) d G)
    (hv : Claim d β n G) (ha : ∀ i ∉ H, p i ≤ power d (-β))
    (hs : (H.card:ℝ) ≤ 10*N n d*L d) (hb : 0.985*L d ≤ B d H p)
    (hu : B d H p ≤ (1+β/5)*L d) :
    ((violations d β G H p).card:ℝ) ≤ 2*(y d β*N n d) := by
  have r := w.toReady
  have hL : 0 < L d := by linarith [r.hL]
  have hcap : (H.card:ℝ) ≤ cap d 0*n := by rwa [r.cap_normal]
  haveI : Nonempty (Outside H) := (outside_half hn
    (by linarith [(r.cap_bound le_rfl r.pos.le).2.1,r.negligible]) H hcap).1
  by_contra! h
  obtain ⟨Y,hY,hy,hdeg⟩ := middle_selection w hn hcut hs
    (show violations d β G H p ⊆ H from filter_subset _ _) h
  have h₁ : Y ⊆ H := hY.trans (filter_subset _ _)
  have hw := high_range (· ∈ H) e.range
  have h₀ := (hv H _ hw (fun i hi => if_neg hi)).2.1 hs
    ((by linarith : 0.984*L d ≤ 0.985*L d).trans hb)
    (hu.trans (mul_le_mul_of_nonneg_right (by linarith [r.pos]) hL.le))
  have hh := (le_div_iff₀ h₀.2.1).mp (h₀.2.2.2 Y ⟨h₁,hy,hdeg⟩)
  have he := (middle_agreement w hn e hc hv ha hs hb hu).1.2.2.2
  have hl := actual_hit r.hd hn (fun i => (e.sites i).1) (vacancy_pos r e ha le_rfl) hh he
  have hm : 0 ≤ M d H p-√(y d β) := by
    have hp : 0 < y d β := rpow_pos_of_pos r.hp _
    have hN : 0 ≤ N n d := by unfold N; positivity
    obtain ⟨i,hi⟩ := card_pos.mp (Nat.cast_pos (α:=ℝ) |>.mp ((by positivity : (0:ℝ) ≤
      2*(y d β*N n d)).trans_lt h))
    have hn₀ : 0 ≤ row G (low (· ∈ H) p) i :=
      sum_nonneg fun j _ => (low_range e.range (A:=(· ∈ H)) ha (rpow_nonneg r.hp.le _) j).1
    exact (pos_of_mul_pos_right (hn₀.trans_lt (mem_filter.mp hi).2)
      (by linarith [(e.range i).2] : 0 ≤ 1-p i)).le
  have h₂ : ∀ i ∈ Y, row G (low (· ∈ H) p) i ≤ (1-high (· ∈ H) p i)*(M d H p-√(y d β)) := by
    intro i hi
    rw [high,if_pos (h₁ hi)]
    exact (mem_filter.mp (hY hi)).2.le
  exact not_le.mpr (good_budget w (low_mass_uniform r e hn hc ha) (wmean_range Y hw).1)
    (hl.trans (violations_upper r hn hy hm hw h₂))
end
end Transition.Field
#print axioms Transition.Field.good

