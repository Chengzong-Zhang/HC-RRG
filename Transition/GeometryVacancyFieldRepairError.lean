import Transition.GeometryVacancyFieldRepair
namespace Transition.Field
noncomputable section
open Real P8Hardcore Finset Classical Filter Vacancy
variable {C l β : ℝ} {n d : ℕ} {G : Graph n} {H : Finset (Fin n)} {p : Fin n → ℝ}

variable {q : ℝ}

theorem phi_ten {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (h : 0.1 ≤ 1-s-t) :
    0 ≤ phi s t ∧ phi s t ≤ 10 := by
  have h₁ : 0 < 1-s := by linarith
  have h₂ : 0.1 ≤ 1-t/(1-s) := by
    rw [le_sub_comm]
    exact (div_le_iff₀ h₁).mpr (by linarith)
  have h₃ : 0 < 1-t/(1-s) := by linarith
  have h₄ := log_le_sub_one_of_pos (inv_pos.mpr h₃)
  rw [log_inv] at h₄
  exact ⟨ht.trans (phi_lower hs ht (by linarith)),h₄.trans
    (by linarith [one_div_le_one_div_of_le (by norm_num : (0:ℝ)<0.1) h₂,
      one_div (1-t/(1-s))])⟩

theorem Anchor.repair_error (a : Anchor d l q) (hr : ∀ i, (G.neighborSet i).ncard = d)
    (hp : ∀ i, 0 ≤ p i ∧ p i ≤ l/(1+l)) :
    totalMismatch G l (repair G l q p) ≤
      (20*d+2*L d+1)*(1+d)*(∑ i, checkCost G l p i) := by
  obtain ⟨e,eg⟩ := a.repaired G (p:=p) (fun i => (hp i).2)
  have hc : 1 ≤ 20*(d:ℝ)+2*L d+1 := by linarith [a.logbig,Nat.cast_nonneg (α:=ℝ) d]
  have h₀ (i) : 0 ≤ checkCost G l p i := (check_range G l p i).1
  have h₁ (i) : 0 ≤ row G (checkCost G l p) i := sum_nonneg (fun j _ => h₀ j)
  have hb (i) (v : Fin n → ℝ) (hv : ∀ j, 0 ≤ v j)
      (hh : ∀ j, G.Adj i j → 0.1 ≤ 1-v i-v j) :
      0 ≤ branch G v i ∧ branch G v i ≤ d*(10:ℝ) := by
    have h (j) (hj : j ∈ neighbors G i) := phi_ten (hv i) (hv j) (hh j (mem_filter.mp hj).2)
    refine ⟨sum_nonneg fun j hj => (h j hj).1,(sum_le_sum fun j hj => (h j hj).2).trans_eq ?_⟩
    rw [sum_const,nsmul_eq_mul,row_size hr]
  have hu (i) : mismatch G l (repair G l q p) i ≤ 20*d+2*L d+1 := by
    have h := hb i _ (fun j => (e.sites j).1.le) (eg i)
    rw [mismatch,defect,abs_le]
    by_cases hi : SoundSite G l p i
    · have h' := hb i _ (fun j => (hp j).1) (fun j hj => by linarith only [hi.2.1 j hj])
      have ht := abs_le.mp hi.2.2
      unfold defect at ht
      rw [show repair G l q p i=p i from if_pos hi]
      constructor <;> linarith [a.logbig]
    · rw [show repair G l q p i=q from if_neg hi]
      have hz : 0 ≤ z l q := a.ref.2.2.symm ▸
        mul_nonneg (Nat.cast_nonneg _) (a.ref.1.le.trans (phi_diag a.ref.1.le a.low).1)
      constructor <;> linarith [a.logbig,a.high]
  have hi (i) : mismatch G l (repair G l q p) i ≤
      (20*d+2*L d+1)*(checkCost G l p i+row G (checkCost G l p) i) := by
    by_cases h : 1 ≤ checkCost G l p i+row G (checkCost G l p) i
    · exact (hu i).trans (le_mul_of_one_le_right (by linarith only [hc]) h)
    have hx : SoundSite G l p i := by
      by_contra hh
      rw [checkCost,if_neg hh] at h
      linarith [h₁ i]
    have hy (j) (hj : j ∈ neighbors G i) : repair G l q p j = p j := by
      apply if_pos
      by_contra hh
      have ht : checkCost G l p j ≤ row G (checkCost G l p) i :=
        single_le_sum (fun k _ => h₀ k) hj
      rw [checkCost,if_neg hh] at ht
      linarith [h₀ i]
    have he : mismatch G l (repair G l q p) i = checkCost G l p i := by
      rw [checkCost,if_pos hx,mismatch,mismatch,defect,defect,branch,branch,
        show repair G l q p i=p i from if_pos hx]
      congr 2
      exact sum_congr rfl fun j hj => by rw [hy j hj]
    rw [he]
    exact (le_add_of_nonneg_right (h₁ i)).trans
      (le_mul_of_one_le_left (add_nonneg (h₀ i) (h₁ i)) hc)
  refine (sum_le_sum (s:=univ) (fun i _ => hi i)).trans_eq ?_
  rw [← mul_sum,sum_add_distrib,row_total hr]
  ring

end
end Transition.Field
#print axioms Transition.Field.Anchor.repair_error
