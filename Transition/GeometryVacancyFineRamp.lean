import Transition.GeometryVacancyFineEmpirical
import Mathlib.Order.Filter.Curry
namespace Transition.Field.Fine
noncomputable section
open Real P8Hardcore Finset Classical Filter Vacancy
variable {n d : ℕ} {G : Graph n} {S T : Finset (Fin n)}
variable {l s θ : ℝ} {p : Fin n → ℝ} {H : Finset (Fin n)}
open Band MeasureTheory
open scoped Topology
variable {q : ℝ} {V : Type} {N' : V → Fin d → V} {v : V}
  {ν : Measure (V → Bool)} [IsProbabilityMeasure ν]
  {m : ℕ → ℕ} {F : ∀ k, Graph (m k)} {p' : ∀ k, Fin (m k) → ℝ}
  {x : (V → Bool) → Band.Star d}
variable {a j : ℝ}

def shrink (r : ℕ) := (r:ℝ)/((r:ℝ)+1)
def ramp (a j : ℝ) (r : ℕ) (z : ℝ) :=
  min (max ((r:ℝ)/a*(z-a)-j) 0) 1

theorem shrink_range (r : ℕ) : 0 ≤ shrink r ∧ shrink r ≤ 1 := by
  unfold shrink
  exact ⟨by positivity,(div_le_one (by positivity)).mpr (by linarith)⟩

theorem shrink_limit : Tendsto shrink atTop (𝓝 1) := by
  have h₀ := tendsto_one_div_add_atTop_nhds_zero_nat.const_sub 1
  rw [sub_zero] at h₀
  apply h₀.congr
  intro r
  unfold shrink
  field_simp

theorem ramp_unit (a j : ℝ) (r : ℕ) (z : ℝ) :
    0 ≤ ramp a j r z ∧ ramp a j r z ≤ 1 :=
  ⟨le_min (le_max_right _ _) zero_le_one,min_le_right _ _⟩

theorem ramp_lip (ha : 0 < a) (j : ℝ) (r : ℕ) (z y : ℝ) :
    |ramp a j r z-ramp a j r y| ≤ (r:ℝ)/a*|z-y| := by
  unfold ramp
  refine (abs_min_sub_min_le_max _ _ _ _).trans (max_le ?_ ?_)
  · refine (abs_max_sub_max_le_abs _ _ _).trans_eq ?_
    rw [show (r:ℝ)/a*(z-a)-j-((r:ℝ)/a*(y-a)-j) = r/a*(z-y) by ring,abs_mul,
      abs_of_nonneg (by positivity : 0 ≤ (r:ℝ)/a)]
  · rw [sub_self,abs_zero]
    positivity

theorem ramp_limit (ha : 0 < a) (hj : 0 ≤ j) (z : ℝ) :
    Tendsto (fun r => ramp a j r z) atTop (𝓝 (if a < z then 1 else 0)) := by
  split
  next h =>
    obtain ⟨n,hn⟩ := exists_nat_gt ((1+j)*a/(z-a))
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop n] with r hr
    have h₁ := (div_lt_iff₀ (sub_pos.mpr h)).mp (hn.trans_le (Nat.cast_le.mpr hr))
    have h₂ : 1 ≤ (r:ℝ)/a*(z-a)-j := by
      rw [le_sub_iff_add_le,div_mul_eq_mul_div,le_div_iff₀ ha]
      exact h₁.le
    exact (min_eq_right (h₂.trans (le_max_left _ _))).symm
  next h =>
    apply tendsto_const_nhds.congr
    intro r
    have h₁ : (r:ℝ)/a*(z-a)-j ≤ 0 :=
      sub_nonpos.mpr ((mul_nonpos_of_nonneg_of_nonpos (by positivity)
        (sub_nonpos.mpr (not_lt.mp h))).trans hj)
    simp [ramp,max_eq_right h₁]

theorem ramp_bound (ha : 0 < a) (r : ℕ) (z : ℝ) :
    ramp a 1 r z ≤ (if a < shrink r*z then 1 else 0) ∧
      (if a < shrink r*z then 1 else 0) ≤ ramp a 0 r z := by
  have he : a < shrink r*z ↔ 1 < (r:ℝ)/a*(z-a) := by
    rw [shrink,div_mul_eq_mul_div,lt_div_iff₀ (by positivity),
      div_mul_eq_mul_div,lt_div_iff₀ ha]
    constructor <;> intro h <;> linarith
  split
  next h =>
    exact ⟨(ramp_unit _ _ _ _).2,le_min
      (le_max_of_le_left (by rw [sub_zero]; exact (he.mp h).le)) le_rfl⟩
  next h =>
    have h₀ := sub_nonpos.mpr (not_lt.mp (mt he.mpr h))
    exact ⟨min_le_of_left_le (max_le h₀ le_rfl),(ramp_unit _ _ _ _).1⟩

end
end Transition.Field.Fine
#print axioms Transition.Field.Fine.ramp_bound
#print axioms Transition.Field.Fine.ramp_limit

