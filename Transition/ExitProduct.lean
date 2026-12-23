import Transition.ExitPath
namespace Transition.ExitPath
open P8Hardcore Finset
noncomputable section
open Classical
variable {A : Type*} [Fintype A]

theorem product_formula (P : A → A → ℝ) (μ : A → ℝ) (n : ℕ) (F : (Fin (n+1) → A) → ℝ) :
    mean μ (fun x => pay P n x F) =
      ∑ w : Fin (n+1) → A, μ (w 0) * (∏ i : Fin n, P (w i.castSucc) (w i.succ)) * F w := by
  induction n generalizing μ with
  | zero =>
    let e : A ≃ (Fin 1 → A) := ⟨fun x _ => x,fun w => w 0,fun _ => rfl,
      fun w => funext fun i => congrArg w (Subsingleton.elim _ i)⟩
    unfold mean
    refine Fintype.sum_equiv e _ _ fun x => ?_
    simp [pay,e]
  | succ n ih =>
    rw [← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (n+2) => A)),Fintype.sum_prod_type]
    unfold mean
    refine sum_congr rfl fun x _ => ?_
    simp only [pay]
    have h := ih (P x) (fun w => F (Fin.cons x w))
    unfold mean at h
    rw [h,mul_sum]
    refine sum_congr rfl fun w _ => ?_
    simp only [Fin.consEquiv_apply,Fin.prod_univ_succ,Fin.castSucc_zero,Fin.cons_zero,
      ← Fin.succ_castSucc,Fin.cons_succ,mul_assoc]
    rfl

theorem leave_product (P : A → A → ℝ) (E : A → Prop) (n : ℕ) (x : A) :
    leave P E n x =
      ∑ w : Fin (n+1) → A, if w 0 = x ∧ ∃ j, ¬ E (w j) then
        ∏ i : Fin n, P (w i.castSucc) (w i.succ) else 0 := by
  let F := fun w : Fin (n+1) → A => if ∃ i, ¬ E (w i) then (1:ℝ) else 0
  calc
    _ = mean (pointMass x) (fun y => pay P n y F) := by simp [mean,pointMass,F,leave]
    _ = _ := by
      rw [product_formula]
      refine sum_congr rfl fun w _ => ?_
      by_cases h : x = w 0 <;> simp [pointMass,h,F,eq_comm (a:=w 0)]
end
end Transition.ExitPath
