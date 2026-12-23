import Transition.GeometryVacancyFineNearUpper
namespace Transition.Field.Fine.Refined
noncomputable section
open Real P8Hardcore Finset Classical Filter Vacancy Band MeasureTheory Empirical
open scoped Topology
attribute [local instance high] Small.stateFintype
set_option maxHeartbeats 4000000
variable {d : ℕ} {B δ s t D : ℝ}
  {n : ℕ → ℕ} {G : ∀ k, Graph (n k)} {b : ℕ → ℝ}
  {u : ∀ k, State (G k) → ℝ}

variable {y : ℝ}

def rare (d : ℕ) (G : ∀ k, Graph (n k)) (b : ℕ → ℝ) (u : ∀ k, State (G k) → ℝ) :=
  Tendsto (fun k => weight (G k) (b k) (u k) (fun X => fraction d X < L d+0.25))
    atTop (𝓝 0)

theorem split_weight {m : ℕ} (F : Graph m) (z : ℝ) (f : State F → ℝ) (d : ℕ) (A : ℝ) :
    mean (density F z f) (fun X => if fraction d X < A then 1 else 0) ≤
      weight F z f (fun X => L d+0.25 ≤ fraction d X ∧ fraction d X < A) +
        weight F z f (fun X => fraction d X < L d+0.25) := by
  rw [weight_eq,weight_eq]
  unfold mean
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro X _
  rw [← mul_add]
  refine mul_le_mul_of_nonneg_left ?_
    (mul_nonneg (hardCore_pos _ _ (fun _ => exp_pos _) X).le (sq_nonneg _))
  by_cases hx : fraction d X < L d+0.25
  · simp only [not_le.mpr hx, false_and, if_false,if_pos hx,zero_add]
    split <;> norm_num
  · simp only [not_lt.mp hx, true_and, if_neg hx,add_zero]
    exact le_rfl

namespace Sample
variable (w : Sample d G b t u D)
include w

theorem lower (q : Degree d) (r : Regime d) (hs : Scale d s)
    (hl : 0 ≤ t) (hu : t ≤ B) (hr : rangeChoice d B δ)
    (hy : Tendsto (fun k => expectation (G k) d (b k) (u k)) atTop (𝓝 y))
    (hrare : rare d G b u) :
    scalarLower (profileWitness d s t δ) y := by
  intro C hC
  by_contra! h
  obtain ⟨A,h₁,h₂⟩ := exists_between h
  have hy₀ : 0 ≤ y := by
    refine ge_of_tendsto hy (Eventually.of_forall fun k => ?_)
    unfold expectation mean
    apply sum_nonneg
    exact fun X _ => mul_nonneg ((w.prob k).1 X) (by unfold fraction; positivity)
  have hA := hy₀.trans_lt h₁
  let E := fun k (X : State (G k)) => L d+0.25 ≤ fraction d X ∧ fraction d X < A
  let η := (A-y)/(4*A)
  have hη : 0 < η := div_pos (sub_pos.mpr h₁) (by positivity)
  have hη' : η*A = (A-y)/4 := by unfold η; field_simp; ring
  unfold rare at hrare
  have hE : ∀ᶠ k in atTop, η ≤ weight (G k) (b k) (u k) (E k) := by
    filter_upwards [hy.eventually (gt_mem_nhds (show y < (A+y)/2 by linarith)),
      hrare.eventually (gt_mem_nhds hη)] with k hk hk'
    have hh := mass_of_lower_violation (w.prob k) (le_refl A)
      (v:=fraction d) (fun X => by unfold fraction; positivity)
    have hh' := hh.trans (mul_le_mul_of_nonneg_left (split_weight (G k) (b k) (u k) d A) hA.le)
    unfold expectation at hk
    apply le_of_mul_le_mul_left _ hA
    unfold E
    linarith only [hh',hk,hη',mul_lt_mul_of_pos_left hk' hA]
  obtain ⟨φ,hφ,X,z,hX,hz,hz'⟩ := selected q r hs hl hu hr w E hη hE
  have h₃ : L d+0.25 ≤ z := ge_of_tendsto hz (Eventually.of_forall fun i => (hX i).1)
  have h₄ : z ≤ A := le_of_tendsto hz (Eventually.of_forall fun i => (hX i).2.le)
  exact not_le.mpr h₂ ((hC z (hz'.resolve_left (by linarith))).trans h₄)

end Sample
end
end Transition.Field.Fine.Refined
#print axioms Transition.Field.Fine.Refined.Sample.lower
