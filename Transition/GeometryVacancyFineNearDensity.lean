import Transition.GeometryVacancyFineNearCost
namespace Transition.Field.Fine.Refined
noncomputable section
open Real P8Hardcore Finset Classical Filter Vacancy
variable {n d : ℕ} {G : Graph n} {S T : Finset (Fin n)}
variable {l s θ : ℝ} {p : Fin n → ℝ} {H : Finset (Fin n)}
variable {a b t u v D : ℝ}

variable {x y : Fin n → ℝ}

namespace Scene
variable (W : Scene d G l s H p)
include W


theorem weighted_lower (hx : admissible d x)
    (hy : ∀ i, factor d l H p*(x i*(1-(row G (Field.low (· ∈ H) p) i-M d H p)-cost d G l H p i)) ≤ y i) :
    factor d l H p*(avg d x - 2*power d (-0.244)) ≤ avg d y := by
  have he (i) :
      x i*(1-(row G (Field.low (· ∈ H) p) i-M d H p)-cost d G l H p i) =
      x i-x i*(row G (Field.low (· ∈ H) p) i-M d H p)-x i*cost d G l H p i := by ring
  refine le_trans ?_ (avg_mono d hy)
  simp only [he,avg_mul,avg_sub]
  apply mul_le_mul_of_nonneg_left _ (show 0 ≤ factor d l H p by linarith only [W.factor_bounds.1])
  linarith only [(abs_le.mp (W.centered hx)).2,W.errors hx]

theorem lower :
    factor d l H p*(avg d (crop d G H p) - 2*power d (-0.244)) ≤ M d H p := by
  have h := W.weighted_lower W.admissible_R W.pointwise_lower
  rw [avg_mass d (Field.low (· ∈ H) p)] at h
  exact h

theorem upper :
    M d H p ≤ factor d l H p*avg d (crop d G H p)+2*power d (-0.244) := by
  let x := Field.low (· ∈ H) p
  let y := fun i => if bad d G p i then 0 else x i
  have hy : admissible d y := by
    apply admissible_le W.admissible_m
    intro i
    by_cases h : bad d G p i
    · rw [show y i = 0 from if_pos h]
      exact ⟨le_rfl,(W.m_bounds i).1⟩
    rw [show y i = x i from if_neg h]
    exact ⟨(W.m_bounds i).1,le_rfl⟩
  have h := avg_mono d W.pointwise_upper
  rw [avg_add,avg_add,avg_mul,avg_mass d (Field.low (· ∈ H) p)] at h
  have h₁ := (abs_le.mp (W.centered hy)).1
  have h₂ := (W.exceptional_cost (t:=power d (-0.245)) (rpow_nonneg W.q.hp.le (-0.245))).trans
    (show L d^4*power d (-0.245) ≤ power d (-0.244) by
      simpa using W.q.absorb (by decide : 4 ≤ 22) (by norm_num : (1:ℝ) ≤ 1000000000)
        (by norm_num : (0.0001:ℝ) ≤ 0.245-0.244))
  unfold y x at h₁
  unfold M at *
  linarith only [h,h₁,h₂]

def target (d : ℕ) (l : ℝ) (H : Finset (Fin n)) (p : Fin n → ℝ) :=
  factor d l H p*(d*exp (-B d H p))

theorem matching :
    |M d H p-target d l H p| ≤ 5*power d (-0.243) := by
  obtain ⟨h₁,h₂⟩ := abs_le.mp W.crop_mean.1
  have ha : 0 ≤ factor d l H p := by linarith only [W.factor_bounds.1]
  have hb := W.q.mono (by norm_num : (0.243:ℝ) ≤ 0.244)
  have hc : 0 ≤ power d (-0.244) := rpow_nonneg W.q.hp.le _
  have hd := mul_le_mul W.factor_bounds.2 hb hc (by norm_num)
  have he := mul_le_mul_of_nonneg_right W.factor_bounds.2 (hc.trans hb)
  have hf := mul_le_mul_of_nonneg_left h₁ ha
  have hg := mul_le_mul_of_nonneg_left h₂ ha
  unfold target
  apply abs_le.mpr
  constructor <;> linarith only [hf,hg,W.upper,W.lower,hd,he,hb,hc]


end Scene
end
end Transition.Field.Fine.Refined

#print axioms Transition.Field.Fine.Refined.Scene.matching
