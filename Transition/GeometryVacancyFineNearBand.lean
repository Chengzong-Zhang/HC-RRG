import Transition.GeometryVacancyFineNearProfile
import Transition.GeometryVacancyFineRateCross
namespace Transition.Field.Fine.Refined
noncomputable section
open Real P8Hardcore Finset Classical Filter Vacancy
variable {n d : ℕ} {G : Graph n} {S T : Finset (Fin n)}
variable {l s θ : ℝ} {p : Fin n → ℝ} {H : Finset (Fin n)}
variable {a b t u v D : ℝ}

variable {c k r γ ζ : ℝ}

def band (a b : ℝ) (p : Fin n → ℝ) := level a p \ level b p

theorem top_zero (e : Supersolution G l p) (hθ : l/(1+l) ≤ 0.5001) :
    cutCount G (top p) (top p) = 0 := by
  refine sum_eq_zero fun i hi => sum_eq_zero fun j hj => ?_
  apply if_neg
  intro he
  have h := (edge e he).trans (mul_le_mul_of_nonneg_right hθ
    (by linarith [(e.range j).2] : 0 ≤ 1-p j))
  linarith only [h,(mem_filter.mp hi).2,(mem_filter.mp hj).2]

theorem band_first (q : Degree d) (hs : Scale d s) (e : Supersolution G l p)
    (hθ : l/(1+l) ≤ 0.5001) (h : Close d s (l/(1+l)) p)
    (hg : Rate.Event d n G) :
    size d (band 0.00001 0.35 p) ≤
      2*power d (-0.241) + 1.337*max 0 (s-size d (strong p)) := by
  let T := band 0.00001 0.35 p
  have hi (i) (hi : i ∈ T) : 0.00001 ≤ p i := (mem_filter.mp (mem_sdiff.mp hi).1).2.le
  have hj := hg.1 (strong p) T sdiff_disjoint.symm (strong_zero e hθ)
  exact Rate.bound q.pos q.hL hs Rate.good_001
    (by linarith only [h.1,q.hl] : 1.999*L d ≤ size d (strong p))
    (Rate.first_cross e q.hL hi) hj

theorem band_other (q : Degree d) (hs : Scale d s) (e : Supersolution G l p)
    (hθ : l/(1+l) ≤ 0.5001) (h : Close d s (l/(1+l)) p)
    (hg : Rate.JointEvent r d n G) (h₁ : Rate.Good r t ζ c k)
    (h₂ : γ+0.00001 ≤ 0.689*t)
    (ha : power d (-γ)/2 ≤ a) (hb : b ≤ 0.498) :
    size d (band a b p) ≤ 2*power d (-ζ) + k*max 0 (s-size d (top p)) := by
  let T := band a b p
  have hi (i) (hi : i ∈ T) : power d (-γ)/2 ≤ p i :=
    ha.trans (mem_filter.mp (mem_sdiff.mp hi).1).2.le
  have hsub : top p ⊆ level b p :=
    fun i hi => mem_filter.mpr ⟨mem_univ _,hb.trans_lt (mem_filter.mp hi).2⟩
  have hj := hg (top p) T (Disjoint.mono_left hsub sdiff_disjoint.symm) (top_zero e hθ)
  exact Rate.bound q.pos q.hL hs h₁
    (by linarith only [h.2.2.1,q.hl] : 1.999*L d ≤ size d (top p))
    (Rate.other_cross e q.hL q.pos (fun i hi => (mem_filter.mp hi).2.le) hi h₂) hj

def Holds (d : ℕ) (γ a : ℝ) := power d (-γ)/2 ≤ a ∧ a ≤ power d (-γ)

theorem width (q : Degree d) (h : 0.0001 ≤ γ) :
    power d (-γ) ≤ 0.000001 := by
  have h₁ := q.grow (by decide : 0 ≤ 22) h
  rw [pow_zero,mul_one] at h₁
  unfold power at h₁ ⊢
  rw [rpow_neg q.hp.le,inv_le_iff_one_le_mul₀ (rpow_pos_of_pos q.hp _)]
  linarith only [h₁]

theorem nested (q : Degree d) (ha : Holds d γ a) (hb : Holds d ζ b)
    (h : 0.0001 ≤ γ-ζ) : a ≤ b := by
  have h₁ := width q h
  refine ha.2.trans (le_trans ?_ hb.1)
  have h₂ := mul_le_mul_of_nonneg_right h₁ (rpow_nonneg q.hp.le (-ζ))
  change power d (-(γ-ζ))*power d (-ζ) ≤ 0.000001*power d (-ζ) at h₂
  rw [show power d (-(γ-ζ))*power d (-ζ) = power d (-γ) by
    unfold power; rw [← rpow_add q.hp]; congr 1; ring] at h₂
  linarith only [h₂,show 0 ≤ power d (-ζ) from rpow_nonneg q.hp.le _]

end
end Transition.Field.Fine.Refined
#print axioms Transition.Field.Fine.Refined.band_other
#print axioms Transition.Field.Fine.Refined.nested
