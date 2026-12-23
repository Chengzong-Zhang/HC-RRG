import Transition.Marking
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

namespace Transition
noncomputable section
open Classical

theorem exp_neg_quadratic {x : ℝ} (hx : 0 ≤ x) :
    Real.exp (-x) ≤ 1-x+x^2/2 := by
  let F (x : ℝ) := 1-x+x^2/2-Real.exp (-x)
  have h (x : ℝ) : HasDerivAt F (-1+x+Real.exp (-x)) x := by
    unfold F
    convert ((((hasDerivAt_const x (1:ℝ)).sub (hasDerivAt_id x)).add
      (((hasDerivAt_id x).pow 2).div_const 2)).sub (((hasDerivAt_id x).neg).exp)) using 1
    simp only [id_eq]
    ring
  have hm : MonotoneOn F (Set.Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici _)
      (fun x _ => (h x).continuousAt.continuousWithinAt)
      (fun x _ => (h x).differentiableAt.differentiableWithinAt)
    intro x _
    rw [(h x).deriv]
    linarith only [Real.one_sub_le_exp_neg x]
  have he := hm (Set.mem_Ici.mpr (le_refl (0:ℝ))) (Set.mem_Ici.mpr hx) hx
  dsimp [F] at he
  norm_num at he
  linarith only [he]

variable {Ω : Type*} [Fintype Ω]

theorem nonneg_exp_tilt (μ U : Ω → ℝ) (hμ : ∀ x, 0 ≤ μ x) (hU : ∀ x, 0 ≤ U x)
    (hOne : ∑ x, μ x = 1) (t : ℝ) (ht : 0 ≤ t) :
    (∑ x, μ x * Real.exp (-(t*U x))) ≤
      Real.exp (-(t*(∑ x, μ x*U x)) + t^2/2*(∑ x, μ x*(U x)^2)) := by
  have h := Finset.sum_le_sum (s:=Finset.univ) fun x _ =>
    mul_le_mul_of_nonneg_left (exp_neg_quadratic (mul_nonneg ht (hU x))) (hμ x)
  refine h.trans ?_
  have he (x : Ω) : μ x*(1-t*U x+(t*U x)^2/2) =
      μ x-t*(μ x*U x)+t^2/2*(μ x*(U x)^2) := by ring
  simp only [he,Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.mul_sum,hOne]
  have h' := Real.add_one_le_exp (-(t*(∑ x, μ x*U x)) + t^2/2*(∑ x, μ x*(U x)^2))
  linarith only [h']

/-- Exact lower-tail exponent obtained by using the second moment of
each nonnegative factor. All trials are independent under the product law. -/
theorem weighted_insertion_tail {K : Type*} [Fintype K] (μ U : Ω → ℝ)
    (hμ : ∀ x, 0 ≤ μ x) (hU : ∀ x, 0 ≤ U x) (hOne : ∑ x, μ x = 1)
    (η : ℝ) (hη : 0 ≤ η) (hm₂ : 0 < ∑ x, μ x*(U x)^2) :
    let m := ∑ x, μ x*U x
    let m₂ := ∑ x, μ x*(U x)^2
    (∑ y : K → Ω, if (∑ j, U (y j)) ≤ (1-η)*(Fintype.card K:ℝ)*m
      then ∏ j, μ (y j) else 0) ≤
      Real.exp (-(Fintype.card K:ℝ)*η^2*m^2/(2*m₂)) := by
  dsimp only
  let m := ∑ x, μ x*U x
  let m₂ := ∑ x, μ x*(U x)^2
  let k : ℝ := Fintype.card K
  let t := η*m/m₂
  let a := (1-η)*k*m
  have ht : 0 ≤ t := div_nonneg (mul_nonneg hη
    (Finset.sum_nonneg fun x _ => mul_nonneg (hμ x) (hU x))) hm₂.le
  change (∑ y : K → Ω, if (∑ j, U (y j)) ≤ a then ∏ j, μ (y j) else 0) ≤ _
  have hb :
      (∑ y : K → Ω, if (∑ j, U (y j)) ≤ a then ∏ j, μ (y j) else 0) ≤
        Real.exp (t*a) * (∑ y : K → Ω, ∏ j, (μ (y j)*Real.exp (-(t*U (y j))))) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun y _ => ?_
    rw [Finset.prod_mul_distrib, ← Real.exp_sum, ← mul_left_comm, ← Real.exp_add]
    have he : (∑ j, -(t*U (y j))) = -(t * ∑ j, U (y j)) := by
      simp only [Finset.sum_neg_distrib,Finset.mul_sum]
    rw [he]
    split_ifs with hy
    · have h₁ := Real.one_le_exp_iff.mpr (sub_nonneg.mpr (mul_le_mul_of_nonneg_left hy ht))
      simpa only [mul_one,sub_eq_add_neg] using
        mul_le_mul_of_nonneg_left h₁ (Finset.prod_nonneg (s:=Finset.univ) fun j _ => hμ (y j))
    · exact mul_nonneg (Finset.prod_nonneg fun _ _ => hμ _) (Real.exp_nonneg _)
  refine hb.trans ?_
  rw [← Fintype.prod_sum (fun (_ : K) x => μ x * Real.exp (-(t*U x)))]
  simp only [Finset.prod_const,Finset.card_univ]
  refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀
    (Finset.sum_nonneg fun x _ => mul_nonneg (hμ x) (Real.exp_nonneg _))
    (nonneg_exp_tilt μ U hμ hU hOne t ht) _) (Real.exp_nonneg _)).trans_eq ?_
  rw [← Real.exp_nat_mul,← Real.exp_add]
  congr 1
  change t*a + k * (-(t*m)+t^2/2*m₂) = -k*η^2*m^2/(2*m₂)
  dsimp only [a,t]
  field_simp [hm₂.ne']
  ring

end
end Transition
