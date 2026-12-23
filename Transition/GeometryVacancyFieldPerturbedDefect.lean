import Transition.GeometryVacancyFieldPerturbedCharge
namespace Transition.Field
noncomputable section
open Real P8Hardcore Finset Classical Filter Vacancy
variable {C l β : ℝ} {n d : ℕ} {G : Graph n} {H : Finset (Fin n)} {p : Fin n → ℝ}

variable {p₀ : ℝ}
namespace Perturbed
variable (a : Perturbed d β G l p H p₀)
include a

theorem signed_shift (i : Fin n) :
    let u := residualLow H p p₀
    |u i| *(delta l p p₀ i+mismatch G l p i) ≤
      -(u i*row G u i)+phi p₀ p₀*row G (residualHigh H p p₀) i + 2*mismatch G l p i := by
  intro u
  have he : z l (p i)-defect G l p i = ∑ j ∈ neighbors G i, phi (p i) (p j) := by
    rw [defect,sub_sub_cancel]; rfl
  have h₁ : -(phi p₀ p₀) ≤ u i := by
    unfold u residualLow low
    split
    · exact neg_nonpos.mpr a.base
    · have hh := phi_lower a.ref.1.le (a.eqs.sites i).1.le
        (by linarith [a.tiny_ref,(a.eqs.range i).2] : p₀+p i < 1)
      change -(phi p₀ p₀) ≤ phi p₀ (p i)-phi p₀ p₀
      linarith only [hh,(a.eqs.sites i).1]
  have h₂ : 0 ≤ row G (residualHigh H p p₀) i :=
    sum_nonneg fun j _ => (a.high_bounds j).1
  have h₃ : u i*((∑ j ∈ neighbors G i, phi p₀ (p j))-z l p₀) ≤
      u i*(z l (p i)-defect G l p i-z l p₀) := by
    rw [he]
    rcases le_total p₀ (p i) with hi|hi
    · have hu : 0 ≤ u i := by
        unfold u residualLow low
        split
        · exact le_rfl
        · exact (sub_nonneg.mpr hi).trans (phi_order a.ref.1.le a.tiny_ref
            a.ref.1.le hi (a.eqs.range i).2).1
      refine mul_le_mul_of_nonneg_left (sub_le_sub ?_ le_rfl) hu
      exact sum_le_sum fun j hj => phi_mono a.ref.1.le hi (a.eqs.sites j).1.le
        (a.eqs.edges i j (mem_filter.mp hj).2)
    · have hu : u i ≤ 0 := by
        unfold u residualLow low
        split
        · exact le_rfl
        · exact sub_nonpos.mpr (sub_nonneg.mp ((sub_nonneg.mpr hi).trans
            (phi_order a.ref.1.le a.tiny_ref (a.eqs.sites i).1.le hi
              (by linarith [a.tiny_ref])).1))
      refine mul_le_mul_of_nonpos_left (sub_le_sub ?_ le_rfl) hu
      exact sum_le_sum fun j _ => phi_mono (a.eqs.sites i).1.le hi (a.eqs.sites j).1.le
        (by linarith [a.tiny_ref,(a.eqs.range j).2])
  rw [← a.branch_shift] at h₃
  have h₄ : |u i| *delta l p p₀ i = -(u i)*(z l (p i)-z l p₀) :=
    (a.radial_estimates i).2.2.2.2.2
  have hu : |u i| ≤ 1 := by
    have hu' : |u i| ≤ 2*weightLow H p p₀ i := a.control.cap i
    linarith only [hu',(a.control.wt i).2,a.small_power]
  have herr : |u i| *mismatch G l p i ≤ mismatch G l p i :=
    mul_le_of_le_one_left (abs_nonneg _) hu
  have hab : -(u i*defect G l p i) ≤ |u i| *mismatch G l p i := by
    rw [mismatch,← abs_mul]
    exact neg_le_abs _
  unfold u at *
  linarith only [h₄,h₃,mul_le_mul_of_nonneg_right h₁ h₂,herr,hab]

theorem high_total : ∑ i, row G (residualHigh H p p₀) i ≤ d*(2*(H.card:ℝ)) := by
  let q := residualHigh H p p₀
  have h₁ : ∑ i, row G q i = d*(∑ i, q i) := by
    unfold row neighbors
    simp only [sum_filter]
    rw [sum_comm,mul_sum]
    refine sum_congr rfl fun i _ => ?_
    simp only [G.adj_comm _ i,← sum_filter,sum_const,nsmul_eq_mul]
    rw [← row_size a.reg i]
    rfl
  have h₂ := sum_le_sum (s:=univ) fun i _ => (a.high_bounds i).2
  rw [← sum_filter,show univ.filter (· ∈ H) = H by ext; simp,sum_const,nsmul_eq_mul,mul_comm] at h₂
  exact h₁.le.trans (mul_le_mul_of_nonneg_left h₂ (Nat.cast_nonneg _))

theorem defect_bound :
    let u := residualLow H p p₀
    ∑ i, |u i| *(delta l p p₀ i+mismatch G l p i) ≤ -(∑ i, u i*row G u i)+10*L d*(0.4*H.card+totalMismatch G l p) := by
  intro u
  have h := sum_le_sum (s:=univ) fun i _ => a.signed_shift i
  rw [sum_add_distrib,sum_add_distrib,sum_neg_distrib,← mul_sum,← mul_sum] at h
  have h₁ := mul_le_mul_of_nonneg_left a.high_total a.base
  have h₂ := a.scale.2.2
  rw [a.ref.2.2] at h₂
  have h₃ : 0 ≤ L d := by linarith [a.wide.hL]
  have hm : 0 ≤ totalMismatch G l p := sum_nonneg fun _ _ => abs_nonneg _
  have hl := mul_le_mul_of_nonneg_right a.wide.hL hm
  unfold totalMismatch at *
  refine h.trans ?_
  linarith only [hm,hl,h₁,mul_le_mul_of_nonneg_right h₂ (Nat.cast_nonneg (α:=ℝ) H.card),
    mul_nonneg h₃ (Nat.cast_nonneg (α:=ℝ) H.card)]

end Perturbed
end
end Transition.Field
#print axioms Transition.Field.Perturbed.defect_bound


