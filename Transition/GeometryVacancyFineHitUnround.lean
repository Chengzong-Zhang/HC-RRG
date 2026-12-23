import Transition.GeometryVacancyFineHitObserved
import Transition.RateRMass
namespace Transition.Field.Fine.Hit
noncomputable section
open Real Finset Classical Filter Vacancy P8Hardcore
variable {n d : ℕ} {C : Type} [Fintype C]
variable {M A v δ : ℝ} {G : SimpleGraph (Fin n)} {H Y : Finset (Fin n)}

variable {w : Fin n → ℝ}


theorem rounded_error (r : Large d) :
    1/(d:ℝ)^2 ≤ power d (-1.244) ∧ 1/(d:ℝ)^2*(20*L d) ≤ power d (-1.244) := by
  have he : 1/(d:ℝ)^2 = power d (-2) := by
    rw [power,rpow_neg r.hp.le,one_div,show (2:ℝ) = ((2:ℕ):ℝ) by norm_num,rpow_natCast]
  have hh : 0 ≤ power d (-2) := rpow_nonneg r.hp.le _
  rw [he]
  refine ⟨rpow_le_rpow_of_exponent_le r.one (by norm_num),
    (mul_le_mul_of_nonneg_left (linear r) hh).trans ?_⟩
  unfold power
  rw [← rpow_add r.hp]
  exact rpow_le_rpow_of_exponent_le r.one (by norm_num)

theorem unround (r : Large d) (hG : ∀ i, (G.neighborSet i).ncard = d)
    (H Y : Finset (Fin n)) (hw : ∀ i, 0 ≤ w i ∧ w i ≤ 1) :
    let m := mean (M₀ d)
    let t := test (M₀ d) (20*L d)
    let s := square (M₀ d)
    let w' := rounded d ∘ w
    obs G H Y w m ≤ obs G H Y w' m ∧
    obs G H Y w' m ≤ obs G H Y w m+count H*power d (-1.244) ∧
    obs G H Y w' t ≤ obs G H Y w t+count H*power d (-1.244) ∧
    obs G H Y w s ≤ obs G H Y w' s := by
  intro m t s w'
  have h₀ (i : Fin n) : 0 ≤ min (vertexVacancy G w i) (M₀ d) :=
    le_min (prod_nonneg fun j _ => sub_nonneg.mpr (hw j).2) (rpow_nonneg r.hp.le _)
  have he (i : Fin n) :
      min (vertexVacancy G w i) (M₀ d) ≤ min (vertexVacancy G w' i) (M₀ d) ∧
      min (vertexVacancy G w' i) (M₀ d) ≤ min (vertexVacancy G w i) (M₀ d)+1/(d:ℝ)^2 := by
    have h := r_round_products (univ.filter (G.Adj i)) w r.pos hw
    refine ⟨min_le_min h.1 le_rfl,?_⟩
    rw [min_def (vertexVacancy G w i) (M₀ d)]
    split
    case isFalse => exact (min_le_right _ _).trans (le_add_of_nonneg_right (by positivity))
    refine (min_le_left _ _).trans (h.2.trans (add_le_add le_rfl ?_))
    refine (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (degree_le hG univ i))
      (show 0 ≤ 1/(d:ℝ)^3 by positivity)).trans_eq ?_
    have hd := r.hp
    field_simp
    ring
  have hc : count H*power d (-1.244) = ∑ _i : Outside H, power d (-1.244) := by
    rw [sum_const,card_univ,nsmul_eq_mul]; rfl
  refine ⟨sum_le_sum (fun i _ => (he i.val).1),?_,?_,
    sum_le_sum (fun i _ => pow_le_pow_left₀ (h₀ i.val) (he i.val).1 2)⟩
  · rw [obs,obs,hc,← sum_add_distrib]
    exact sum_le_sum fun i _ => (he i.val).2.trans (add_le_add le_rfl (rounded_error r).1)
  · rw [obs,obs,hc,← sum_add_distrib]
    refine sum_le_sum fun i _ => ?_
    have hh : 0 ≤ min (degreeInto G Y i.val:ℝ) (20*L d) :=
      le_min (Nat.cast_nonneg _) (by linarith [r.hl])
    refine (mul_le_mul_of_nonneg_right (he i.val).2 hh).trans ?_
    rw [add_mul]
    exact add_le_add le_rfl ((mul_le_mul_of_nonneg_left (min_le_right _ _)
      (by positivity : 0 ≤ 1/(d:ℝ)^2)).trans (rounded_error r).2)

end
end Transition.Field.Fine.Hit
#print axioms Transition.Field.Fine.Hit.unround
