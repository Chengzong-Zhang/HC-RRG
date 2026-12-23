import Transition.GeometryVacancyFieldPerturbed
import Transition.GeometryVacancyFieldSoloCut
namespace Transition.Field
noncomputable section
open Real P8Hardcore Finset Classical Filter Vacancy
variable {C l β : ℝ} {n d : ℕ} {G : Graph n} {H : Finset (Fin n)} {p : Fin n → ℝ}

variable {p₀ : ℝ}
namespace Perturbed
variable (a : Perturbed d β G l p H p₀)
include a

theorem weight_row (i : Fin n) :
    row G (weightLow H p p₀) i ≤ 3*L d+(delta l p p₀ i+mismatch G l p i) := by
  have h₀ : row G (weightLow H p p₀) i ≤ row G p i+d*p₀ := by
    unfold row
    rw [← row_size a.reg i,← nsmul_eq_mul,← sum_const,← sum_add_distrib]
    refine sum_le_sum fun j _ => ?_
    unfold weightLow low
    split
    · exact add_nonneg (a.eqs.sites j).1.le a.ref.1.le
    · exact le_rfl
  unfold delta
  linarith only [h₀,a.eqs.row_le i,a.scale.1,a.scale.2.2,
    le_abs_self (z l (p i)-z l p₀),a.wide.hL]

theorem weight_sum (hm : (d:ℝ)/n*totalMismatch G l p ≤ 1) (hc : CriticalCut 1000 (tiny d β) d G) :
    (∑ i, weightLow H p p₀ i)/N n d ≤ 4*L d := by
  have h₁ (i : Fin n) : weightLow H p p₀ i ≤ low (· ∈ H) p i+p₀ := by
    by_cases hi : i ∈ H
    · simpa [weightLow,low,hi] using a.ref.1.le
    · simp [weightLow,low,hi]
  have h₂ := sum_le_sum (s:=univ) (fun i _ => h₁ i)
  rw [sum_add_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at h₂
  have hd := a.wide.hp
  have hn : 0 < (n:ℝ) := Nat.cast_pos.mpr a.hn
  refine (div_le_div_of_nonneg_right h₂ (by unfold N; positivity : 0 ≤ N n d)).trans ?_
  have h₃ : ((∑ i, low (· ∈ H) p i)+n*p₀)/N n d = M d H p+d*p₀ := by
    unfold M Vacancy.mass N
    field_simp
    <;> ring
  rw [h₃]
  linarith only [approx_mass a.wide.toReady a.eqs a.hn hm hc a.out,a.scale.1,a.wide.hL]

theorem base : 0 ≤ phi p₀ p₀ := a.ref.1.le.trans (phi_diag a.ref.1.le a.tiny_ref).1

theorem high_bounds (i : Fin n) :
    0 ≤ residualHigh H p p₀ i ∧ residualHigh H p p₀ i ≤ if i ∈ H then (2:ℝ) else 0 := by
  by_cases hi : i ∈ H
  · have h := phi_order a.ref.1.le a.tiny_ref a.ref.1.le
      (a.scale.2.1.trans (a.hin i hi)) (a.eqs.range i).2
    have hh : (p i-p₀)/(1-p₀-p i) ≤ 2 :=
      (div_le_iff₀ (by linarith [a.tiny_ref,(a.eqs.range i).2])).mpr
        (by linarith [a.tiny_ref,(a.eqs.range i).2])
    simp only [residualHigh,high,if_pos hi]
    exact ⟨(sub_nonneg.mpr (a.scale.2.1.trans (a.hin i hi))).trans h.1,h.2.trans hh⟩
  · simp [residualHigh,high,hi]

theorem branch_shift (i : Fin n) :
    row G (residualLow H p p₀) i + row G (residualHigh H p p₀) i =
      (∑ j ∈ neighbors G i, phi p₀ (p j))-z l p₀ := by
  rw [a.ref.2.2,← row_size a.reg i,← nsmul_eq_mul,← sum_const,← sum_sub_distrib,
    row,row,← sum_add_distrib]
  refine sum_congr rfl fun j _ => ?_
  by_cases hj : j ∈ H <;> simp [residualLow,residualHigh,low,high,hj]
end Perturbed
end
end Transition.Field
#print axioms Transition.Field.Perturbed.weight_sum
#print axioms Transition.Field.Perturbed.branch_shift

