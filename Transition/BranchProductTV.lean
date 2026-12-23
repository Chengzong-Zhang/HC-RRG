import Transition.BranchObservationTV

namespace Transition.BranchPosterior
open Finset P8Hardcore
noncomputable section

private theorem pair_tv {A B : Type} [Fintype A] [Fintype B] (μ ν : A → ℝ) (p r : B → ℝ)
    (hν : IsProbability ν) (hp : IsProbability p) :
    totalVariation (fun x : A × B => μ x.1*p x.2) (fun x => ν x.1*r x.2) ≤
      totalVariation μ ν + totalVariation p r := by
  unfold totalVariation
  rw [← add_div]
  apply div_le_div_of_nonneg_right _ (by norm_num)
  rw [Fintype.sum_prod_type]
  calc
    _ ≤ ∑ a, ∑ b, (|μ a-ν a| * p b + ν a*|p b-r b|) := by
      refine sum_le_sum fun a _ => sum_le_sum fun b _ => ?_
      rw [show μ a*p b-ν a*r b = (μ a-ν a)*p b + ν a*(p b-r b) by ring]
      exact (abs_add_le _ _).trans_eq (by rw [abs_mul,abs_mul,abs_of_nonneg (hp.1 b),abs_of_nonneg (hν.1 a)])
    _ = _ := by simp only [sum_add_distrib,← mul_sum,hp.2,mul_one,← sum_mul,hν.2,one_mul]

/-- Changing the boundary conditions of independent branches costs at
most the sum of their individual total variation distances. -/
theorem product_tv {Ω : Type} [Fintype Ω] (m : ℕ) (μ ν : Fin m → Ω → ℝ)
    (hμ : ∀ j, IsProbability (μ j)) (hν : ∀ j, IsProbability (ν j)) :
    totalVariation (fun w : Fin m → Ω => ∏ j, μ j (w j)) (fun w => ∏ j, ν j (w j)) ≤
      ∑ j, totalVariation (μ j) (ν j) := by
  induction m with
  | zero => simp [totalVariation]
  | succ m ih =>
    let p (w : Fin m → Ω) := ∏ j, μ j.succ (w j)
    let r (w : Fin m → Ω) := ∏ j, ν j.succ (w j)
    have hp : IsProbability p := by
      refine ⟨fun w => prod_nonneg fun j _ => (hμ j.succ).1 _,?_⟩
      unfold p
      rw [← Fintype.prod_sum]
      simp only [(hμ _).2,prod_const_one]
    have he : totalVariation (fun w : Fin (m+1) → Ω => ∏ j, μ j (w j))
        (fun w => ∏ j, ν j (w j)) =
          totalVariation (fun x : Ω × (Fin m → Ω) => μ 0 x.1*p x.2)
            (fun x => ν 0 x.1*r x.2) := by
      unfold totalVariation
      rw [← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (m+1) => Ω))]
      congr 1
      exact sum_congr rfl fun x _ => by
        simp only [Fin.consEquiv_apply,Fin.prod_univ_succ,Fin.cons_zero,Fin.cons_succ,p,r]
    rw [he,Fin.sum_univ_succ]
    exact (pair_tv _ _ p r (hν 0) hp).trans
      (add_le_add_left (ih _ _ (fun j => hμ j.succ) (fun j => hν j.succ)) _)

end
end Transition.BranchPosterior

#print axioms Transition.BranchPosterior.product_tv
