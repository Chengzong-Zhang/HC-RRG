import Transition.GeometryVacancyFineNearSelection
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

def density {m : ℕ} (F : Graph m) (z : ℝ) (f : State F → ℝ) (X : State F) :=
  Transition.law F (exp z) X*(f X)^2

def expectation {m : ℕ} (F : Graph m) (d : ℕ) (z : ℝ) (f : State F → ℝ) :=
  mean (density F z f) (fraction d)

def weight {m : ℕ} (F : Graph m) (z : ℝ) (f : State F → ℝ) (A : State F → Prop) :=
  mean (Transition.law F (exp z)) (fun X => if A X then (f X)^2 else 0)

theorem weight_eq {m : ℕ} (F : Graph m) (z : ℝ) (f : State F → ℝ) (A : State F → Prop) :
    weight F z f A = mean (density F z f) (fun X => if A X then 1 else 0) := by
  unfold weight mean density
  exact sum_congr rfl fun X _ => by by_cases h : A X <;> simp [h]

namespace Sample
variable (w : Sample d G b t u D)
include w

theorem prob (k : ℕ) : IsProbability (density (G k) (b k) (u k)) :=
  ⟨fun X => mul_nonneg (hardCore_pos _ _ (fun _ => exp_pos _) X).le (sq_nonneg _),w.norm k⟩

theorem fraction_le (k : ℕ) (X : State (G k)) : fraction d X ≤ d := by
  have hp : 0 < (n k:ℝ) := Nat.cast_pos.mpr (w.positive k)
  have hx : (X.val.card:ℝ) ≤ n k := Nat.cast_le.mpr ((card_le_univ _).trans_eq (Fintype.card_fin _))
  exact mul_le_of_le_one_right (Nat.cast_nonneg _) ((div_le_one hp).mpr hx)

theorem upper (q : Degree d) (r : Regime d) (hs : Scale d s)
    (hl : 0 ≤ t) (hu : t ≤ B) (hr : rangeChoice d B δ)
    (hy : Tendsto (fun k => expectation (G k) d (b k) (u k)) atTop (𝓝 y)) :
    scalarUpper (eligible d s t δ) y := by
  intro C hC
  by_contra! h
  obtain ⟨A,h₁,h₂⟩ := exists_between h
  have hA : 0 ≤ A := (zero_le_one.trans q.hl).trans
    ((hC (L d) (Or.inl le_rfl)).trans h₁.le)
  let E := fun k (X : State (G k)) => A < fraction d X
  obtain ⟨φ,hφ,X,z,hX,hz,hz'⟩ := selected q r hs hl hu hr w E
    (div_pos (sub_pos.mpr h₂) (show 0 < 2*(d:ℝ) by have := q.hp; positivity)) (by
      filter_upwards [hy.eventually (lt_mem_nhds (show (y+A)/2 < y by linarith))] with k hk
      change (y-A)/(2*d) ≤ weight (G k) (b k) (u k) (E k)
      rw [weight_eq,div_le_iff₀ (by have := q.hp; positivity)]
      have hh := mass_of_upper_violation (w.prob k) hA (w.fraction_le k)
      unfold expectation at hk
      unfold E
      linarith only [hk,hh])
  have h₃ := ge_of_tendsto hz (Eventually.of_forall fun i => (hX i).le)
  exact not_le.mpr h₁ (h₃.trans (hC z hz'))
end Sample
end
end Transition.Field.Fine.Refined
#print axioms Transition.Field.Fine.Refined.Sample.upper
