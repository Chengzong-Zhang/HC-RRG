import Transition.BranchPosteriorContraction
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

namespace Transition.BranchPosterior
open Classical Filter Real
open scoped Topology
noncomputable section

private theorem log_vacancy_lower {q : ℝ} (hq : 0 ≤ q) (h : q ≤ 1/2) :
    -2*q ≤ log (1-q) := by
  have hp : 0 < 1-q := by linarith
  have hh := log_le_sub_one_of_pos (inv_pos.mpr hp)
  rw [log_inv] at hh
  have hr : (1-q)⁻¹ - 1 ≤ 2*q := by
    rw [inv_eq_one_div,sub_le_iff_le_add,div_le_iff₀ hp]
    nlinarith only [mul_nonneg hq (show 0 ≤ 1-2*q by linarith)]
  linarith only [hh,hr]

private theorem branch_mass_lower {b : ℕ} {a l q M : ℝ} (ha : 0 < a) (hl : a ≤ l)
    (hq : 0 ≤ q) (hb : 2*M < b) (hM : (b:ℝ)*q ≤ M)
    (hfix : l*(1-q)^b*(1-q) = q) : a*exp (-2*M)/2 ≤ q := by
  have hhalf : q ≤ 1/2 := by
    by_contra! h
    have hh := mul_le_mul_of_nonneg_left h.le (Nat.cast_nonneg b)
    linarith only [hM,hb,hh]
  have hp : 0 < 1-q := by linarith
  have hlog := mul_le_mul_of_nonneg_left (log_vacancy_lower hq hhalf) (Nat.cast_nonneg b : 0 ≤ (b:ℝ))
  have hx : -2*M ≤ (b:ℝ)*log (1-q) := by nlinarith only [hlog,hM]
  have he := exp_le_exp.mpr hx
  rw [exp_nat_mul,exp_log hp] at he
  have hh := mul_le_mul hl he (exp_nonneg _) (ha.le.trans hl)
  calc
    _ = (a*exp (-2*M))*(1/2) := by ring
    _ ≤ (l*(1-q)^b)*(1-q) := mul_le_mul hh (by linarith) (by norm_num)
      (mul_nonneg (ha.le.trans hl) (pow_nonneg hp.le _))
    _ = q := hfix

/-- The variance recursion contracts uniformly for all activities in the
bounded range, once the branching number is sufficiently large. -/
theorem reconstruction_uniform : ∀ ε : ℝ, 0 < ε → ∃ B : ℕ, ∀ b ≥ B,
    ∀ l q m : ℝ, 0 ≤ l → l ≤ 2 → 0 ≤ q → q ≤ l/(1+l) →
      0 ≤ m → m ≤ 1-q-q/(1+l) → l*(1-q)^b*(1-q) = q →
      (1-q)*l^2*b*m^(b-1) ≤ ε := by
  intro ε hε
  let C := 3*exp (1/3)
  have hC : 0 < C := by unfold C; positivity
  let a := ε/(3*C)
  have ha : 0 < a := by unfold a; positivity
  let f (x : ℝ) := x*exp (-x/3)
  have hf₀ (x : ℝ) (hx : 0 ≤ x) : 0 ≤ f x := by unfold f; positivity
  have hf₃ (x : ℝ) : f x ≤ 3 := by
    have hx : x/3 ≤ exp (x/3) := by linarith only [add_one_le_exp (x/3)]
    have h := (mul_le_mul_of_nonneg_right hx (exp_nonneg (-(x/3))))
    rw [← exp_add,add_neg_cancel,exp_zero] at h
    have he : x*exp (-x/3) = 3*(x/3*exp (-(x/3))) := by
      rw [show -x/3 = -(x/3) by ring]
      ring
    unfold f
    rw [he]
    linarith only [h]
  have hf : Tendsto f atTop (𝓝 0) := by
    refine (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 1 (1/3) (by norm_num)).congr ?_
    intro x
    simp only [rpow_one,f]
    rw [show -(1/3:ℝ)*x = -x/3 by ring]
  obtain ⟨M,hM⟩ := eventually_atTop.mp
    (hf.eventually (eventually_le_nhds (show 0 < ε/(2*C) by positivity)))
  let c := a*exp (-2*M)/2
  have hc : 0 < c := by unfold c; positivity
  obtain ⟨B,hB⟩ := eventually_atTop.mp
    (tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop (max (2*M) (M/c))))
  refine ⟨max B 1,fun b hb l q m hl hl' hq hq' hm hm' hfix => ?_⟩
  have hb' : (max (2*M) (M/c)) < (b:ℝ) := hB b ((le_max_left _ _).trans hb)
  have hcoef := reconstruction_coefficient ((le_max_right _ _).trans hb) hl hl' hq hq' hm hm' hfix
  let x := (b:ℝ)*q
  refine hcoef.trans ?_
  rw [show 3*exp (1/3)*l*((b:ℝ)*q)*exp (-(b:ℝ)*q/3) = C*l*f x by
    dsimp only [C,f,x]
    rw [show -(b:ℝ)*q/3 = -((b:ℝ)*q)/3 by ring, mul_assoc (3*exp (1/3)*l)]]
  by_cases hsmall : l < a
  · have hh := mul_le_mul hsmall.le (hf₃ x) (hf₀ x (by unfold x; positivity)) ha.le
    have hh' := mul_le_mul_of_nonneg_left hh hC.le
    convert hh' using 1
    · ring
    · dsimp [a]
      field_simp [hC.ne'] <;> ring
  · have hx : M ≤ x := by
      by_contra hn
      have hlt : x < M := lt_of_not_ge hn
      have h := branch_mass_lower ha (le_of_not_gt hsmall) hq
        ((le_max_left _ _).trans_lt hb') hlt.le hfix
      have hq' := mul_le_mul_of_nonneg_left h (Nat.cast_nonneg b : 0 ≤ (b:ℝ))
      have hbc := (div_lt_iff₀ hc).mp ((le_max_right _ _).trans_lt hb')
      exact hn (show M ≤ x from hbc.le.trans hq')
    have hh := mul_le_mul hl' (hM _ hx) (hf₀ x (by unfold x; positivity)) (by norm_num : 0 ≤ (2:ℝ))
    have hh' := mul_le_mul_of_nonneg_left hh hC.le
    convert hh' using 1
    · ring
    · field_simp [hC.ne'] <;> ring

end
end Transition.BranchPosterior

#print axioms Transition.BranchPosterior.reconstruction_uniform
