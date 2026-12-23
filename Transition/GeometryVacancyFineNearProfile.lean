import Transition.GeometryVacancyFineNear
import Transition.GeometryVacancyFineRateTable
namespace Transition.Field.Fine.Refined
noncomputable section
open Real P8Hardcore Finset Classical Filter Vacancy
variable {n d : ℕ} {G : Graph n} {S T : Finset (Fin n)}
variable {l s θ : ℝ} {p : Fin n → ℝ} {H : Finset (Fin n)}
variable {a b t u v D : ℝ}


def size (d : ℕ) (H : Finset (Fin n)) := (H.card:ℝ)/N n d

def Close (d : ℕ) (s θ : ℝ) (p : Fin n → ℝ) :=
  let t := size d (strong p)
  let v := size d (top p)
  let D := deficit d θ p
  1.9999*L d ≤ t ∧ t ≤ s+1/d ∧
  1.9994*L d ≤ v ∧ v ≤ t ∧
  0.0015*(t-v) ≤ D ∧ D+0.04*max 0 (s-t) ≤ 0.0000006*L d+2*log (L d)

theorem size_mono (d : ℕ) (h : S ⊆ T) : size d S ≤ size d T :=
  div_le_div_of_nonneg_right (Nat.cast_le.mpr (card_le_card h)) (by unfold N; positivity)

theorem close (r : Degree d) (hs : Scale d s) (e : Supersolution G l p)
    (hθ : 0.4995 ≤ l/(1+l)) (hu : l ≤ exp (5*log (L d)/L d))
    (hu' : l/(1+l) ≤ 0.5001) (hh : Concentrated d l p) (hg : Rate.Event d n G) :
    Close d s (l/(1+l)) p := by
  let A := level (power d (-β)) p
  have hin (i) (hi : i ∈ A) : power d (-β)/2 ≤ p i := by
    linarith only [(e.sites i).1,(mem_filter.mp hi).2]
  have hout (i) (hi : i ∉ A) : p i ≤ power d (-β) :=
    le_of_not_gt fun h => hi (mem_filter.mpr ⟨mem_univ _,h⟩)
  obtain ⟨hB,hS⟩ := hh A hin hout
  obtain ⟨ht,_,_,hb⟩ := hS s hs
  have h₁ := hg.1 (strong p) ∅ (by simp) (strong_zero e hu')
  simp only [cutCount,sum_empty,sum_const_zero,card_empty,Nat.cast_zero,zero_div] at h₁
  have h₂ := Rate.upper r.pos hs (by linarith only [ht,r.hL] :
    0 < (strong p).card/N n d) h₁
  have h₃ := deficit_lower (d:=d) e hθ
  have h₄ := size_mono d (top_sub p)
  unfold size at h₄
  have h₅ : power d (-0.01) ≤ 1 := rpow_le_one_of_one_le_of_nonpos r.one (by norm_num)
  have h₆ : deficit d (l/(1+l)) p + 0.04*max 0 (s-(strong p).card/N n d) ≤
      0.0000006*L d+2*log (L d) := by
    linarith only [hb,hB,theta_scale r hs e.activity hu,r.loglo,r.hL,h₅]
  have h₇ := (scale_sandwich r.pos r.hL hs).2.2
  have h₈ : 1.9999*L d ≤ (strong p).card/N n d := by
    linarith only [h₃,h₄,h₆,h₇,r.loghi,r.hL,le_max_right (0:ℝ) (s-(strong p).card/N n d)]
  have h₉ : 1.9994*L d ≤ (top p).card/N n d := by
    linarith only [h₃,h₆,h₈,r.loghi,r.hL,le_max_left (0:ℝ) (s-(strong p).card/N n d)]
  exact ⟨h₈,h₂,h₉,h₄,h₃,h₆⟩

end
end Transition.Field.Fine.Refined
#print axioms Transition.Field.Fine.Refined.close
