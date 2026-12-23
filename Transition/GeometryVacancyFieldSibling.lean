import Transition.RateGibbsBand
namespace Transition.Field
noncomputable section
open Band Real Finset Classical
variable {A : Type} [Fintype A] {d : ℕ} {l : ℝ}

theorem split_sum (b : Fin d → Branch A) (i : Fin d) (F : (Fin d → A) → ℝ)
    (h : ∀ x y, (∀ j, j ≠ i → x j = y j) → F x = F y) :
    (∑ x, (∏ j, (b j).weight (x j)) * ((if (b i).occupied (x i) then (1:ℝ) else 0)*F x)) =
      (b i).p * ∑ x, (∏ j, (b j).weight (x j))*F x := by
  let e := (Equiv.funSplitAt i A).symm
  rw [← e.sum_comp,← Equiv.sum_comp e (fun x => (∏ j, (b j).weight (x j))*F x),
    Fintype.sum_prod_type_right,Fintype.sum_prod_type_right,mul_sum]
  apply sum_congr rfl
  intro y _
  have h₀ (x : A) : e (x,y) i = x := by simp [e,Equiv.funSplitAt,Equiv.piSplitAt]
  have h₁ (x : A) (j) (hj : j ≠ i) : e (x,y) j = y ⟨j,hj⟩ := by
    simp [e,Equiv.funSplitAt,Equiv.piSplitAt,hj]
  haveI : Nonempty A := by
    by_contra hA
    exact (b i).pos.ne' (sum_eq_zero fun a _ => False.elim (hA ⟨a⟩))
  let x₀ := Classical.arbitrary A
  let T := ∏ j ∈ univ.erase i, (b j).weight (e (x₀,y) j)
  have h₂ (x : A) :
      (∏ j, (b j).weight (e (x,y) j)) = (b i).weight x*T := by
    rw [← mul_prod_erase _ _ (mem_univ i),h₀]
    congr 1
    exact prod_congr rfl fun j hj => by
      rw [h₁ _ _ (mem_erase.mp hj).1,h₁ _ _ (mem_erase.mp hj).1]
  have h₃ (x : A) : F (e (x,y)) = F (e (x₀,y)) :=
    h _ _ fun j hj => by rw [h₁ _ _ hj,h₁ _ _ hj]
  have h₄ (x : A) : (b i).weight x*T*((if (b i).occupied x then (1:ℝ) else 0)*F (e (x₀,y))) =
      (b i).occ x*T*F (e (x₀,y)) := by
    unfold Branch.occ
    split <;> ring
  simp only [h₂,h₀,h₃,h₄,← sum_mul,(b i).split.1]
  unfold Branch.Z
  ring

end
end Transition.Field
#print axioms Transition.Field.split_sum

