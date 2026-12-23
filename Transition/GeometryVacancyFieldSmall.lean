import Transition.GeometryVacancyFieldEarly
import Transition.GeometryVacancyFieldEarlyChoice
import Transition.GeometryVacancyFieldEarlyBudget
import Transition.GeometryVacancyFieldHits
import Transition.GeometryVacancyFieldGoodBudget
namespace Transition.Field
noncomputable section
open Real P8Hardcore Finset Classical Filter Vacancy
variable {C l β : ℝ} {n d : ℕ} {G : Graph n} {H : Finset (Fin n)} {p : Fin n → ℝ}

theorem early_row (r : Ready d β) (e : Equations G l p)
    {i : Fin n} (hi : power d (-β)/2 ≤ p i) :
    row G (low (· ∈ H) p) i ≤ β*L d+log 2.1 := by
  have h₀ : row G (low (· ∈ H) p) i ≤ row G p i := by
    refine sum_le_sum fun j _ => ?_
    unfold low
    split
    · exact (e.sites j).1.le
    · exact le_rfl
  have hp := (e.sites i).1
  have hq : 0 < 1-p i := by linarith [(e.range i).2]
  have hl := e.activity
  have hd : 0 < power d (-β) := rpow_pos_of_pos r.hp _
  have hu : l*(1-p i)/p i ≤ 2.1/power d (-β) := by
    rw [div_le_div_iff₀ hp hd]
    linarith only [hi,mul_le_mul_of_nonneg_right e.bounded hd.le,mul_pos (mul_pos hl hp) hd]
  refine (h₀.trans (e.row_le i)).trans ((log_le_log (by positivity : 0 < l*(1-p i)/p i) hu).trans_eq ?_)
  rw [log_div (by norm_num) hd.ne',power,log_rpow r.hp,L]
  ring

theorem small (w : Wide d β) (hn : 0 < n) (e : Equations G l p)
    (hc : CriticalCut 1000 (tiny d β) d G) (hcut : CriticalCut 1000 (1/2) d G)
    (hv : Claim d β n G) (hin : ∀ i ∈ H, power d (-β)/2 ≤ p i)
    (ha : ∀ i ∉ H, p i ≤ power d (-β)) (hb : B d H p ≤ 0.986*L d) :
    (H.card:ℝ) ≤ 2*(y d β*N n d) := by
  have r := w.toReady
  have hL : 0 < L d := by linarith [r.hL]
  have hs := early_size r hn hin hb
  have hcap := hs.trans (cap_first r n)
  haveI : Nonempty (Outside H) := (outside_half hn
    (by linarith [(r.cap_bound r.pos.le le_rfl).2.1,r.negligible]) H hcap).1
  by_contra! h
  obtain ⟨Y,hY,hy,hdeg⟩ := early_selection w hn hcut hs h
  have h₀ := (hv H _ (high_range (· ∈ H) e.range) (fun i hi => if_neg hi)).1 hs
    (hb.trans (by linarith))
  obtain ⟨he,hR⟩ := early_agreement w hn e hc hv hin ha hb
  have ht : trunc d β ≤ 1 := rpow_le_one_of_one_le_of_nonpos r.one (by linarith [r.pos])
  have hl := actual_hit r.hd hn (fun i => (e.sites i).1) (vacancy_pos r e ha ht)
    (h₀.2 Y ⟨hY,hy,hdeg⟩) he.2.2.2
  have hm : 0.005*L d ≤ M d H p := by
    have hp : 0 < y d β := rpow_pos_of_pos r.hp _
    obtain ⟨i,hi⟩ := card_pos.mp (Nat.cast_pos (α:=ℝ) |>.mp ((by unfold N; positivity :
      (0:ℝ) ≤ 2*(y d β*N n d)).trans_lt h))
    have hh : p i ≤ l := (e.sites i).2.trans (div_le_self e.activity.le (by linarith [e.activity]))
    exact early_lower w he.1 (low_mass_uniform r e hn hc ha) ((hin i hi).trans hh) hR he.2.1
  have h₁ : 0 ≤ β*L d+log 2.1 := add_nonneg (mul_nonneg r.pos.le hL.le) (log_nonneg (by norm_num))
  have h₂ := violations_upper r hn hy h₁ (p:=fun _ => 0)
    (A:=row G (low (· ∈ H) p)) (by intro; norm_num)
    (fun i hi => by simpa using early_row (H:=H) r e (hin i (hY hi)))
  simp only [wMean,sum_const_zero,zero_div,sub_zero,mul_one] at h₂
  exact not_le.mpr (early_budget w hm) (hl.trans h₂)
end
end Transition.Field
#print axioms Transition.Field.small

