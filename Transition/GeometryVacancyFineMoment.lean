import Transition.GeometryVacancyFineRampLaw
import Transition.GeometryVacancyFineShrink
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
variable {a y : ℝ}

def cutTest (a : ℝ) (w : Bool) (z : ℝ) := (if a < z then (1:ℝ) else 0)*test w z

theorem cut_sandwich (ha : 0 < a) (w : Bool) (r : ℕ) (hy : 0 ≤ y) :
    shrink r*(ramp a 1 r y*test w y) ≤ cutTest a w (shrink r*y) ∧
    cutTest a w (shrink r*y) ≤ ramp a 0 r y*test w y := by
  have h₀ : 0 ≤ test w y := by cases w; exact zero_le_one; exact hy
  obtain ⟨h₁,h₂⟩ := ramp_bound ha r y
  obtain ⟨hz,hz'⟩ := shrink_range r
  have hv : shrink r*test w y ≤ test w (shrink r*y) ∧ test w (shrink r*y) ≤ test w y := by
    cases w
    · exact ⟨by simpa [test] using hz',le_rfl⟩
    · exact ⟨le_rfl,mul_le_of_le_one_left hy hz'⟩
  unfold cutTest
  rw [mul_left_comm]
  exact ⟨mul_le_mul h₁ hv.1 (mul_nonneg hz h₀) ((ramp_unit _ _ _ _).1.trans h₁),
    mul_le_mul h₂ hv.2 ((mul_nonneg hz h₀).trans hv.1) (ramp_unit _ _ _ _).1⟩

def fieldAt (p : ∀ k, Fin (m k) → ℝ) (u : ℕ × ℕ) :=
  down (shrink u.1) (p u.2)

theorem cut_law_of_project (ha : 0 < a) (w : Bool) (hlaw : ProjectLaw p' ν x)
    (hm : Measurable x) (hae : ∀ᵐ ω ∂ν, Aligned l (x ω))
    (hlocal : ∀ k, Supersolution (F k) l (p' k)) :
    Tendsto (fun u => rateAvg (cutTest a w ∘ fieldAt p' u)) stages
      (𝓝 (limitTest x ν a w)) := by
  have hx : ∀ᵐ ω ∂ν, (x ω).1 ∈ Set.Icc (0:ℝ) 1 := by
    filter_upwards [hae] with ω hw
    have hl := (hlocal 0).activity
    have e := hw.equation hl
    exact ⟨e.1.le,e.2.1.trans ((div_le_one (by positivity)).mpr (by linarith))⟩
  have h₁ := (shrink_limit.comp stages_fst).mul
    (ramp_law ha zero_le_one w hlaw hm hx)
  rw [one_mul] at h₁
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le h₁
    (ramp_law ha le_rfl w hlaw hm hx) ?_ ?_
  · intro u
    simp only [Function.comp_apply,rateAvg,← mul_div_assoc,mul_sum]
    exact div_le_div_of_nonneg_right (sum_le_sum fun i _ =>
      (cut_sandwich ha w u.1 ((hlocal u.2).sites i).1.le).1) (Nat.cast_nonneg _)
  · intro u
    exact div_le_div_of_nonneg_right (sum_le_sum fun i _ =>
      (cut_sandwich ha w u.1 ((hlocal u.2).sites i).1.le).2) (Nat.cast_nonneg _)

theorem size_law_of_project (ha : 0 < a) (hlaw : ProjectLaw p' ν x)
    (hm : Measurable x) (hae : ∀ᵐ ω ∂ν, Aligned l (x ω))
    (hlocal : ∀ k, Supersolution (F k) l (p' k)) :
    Tendsto (fun u => (level a (fieldAt p' u)).card/N (m u.2) d) stages
      (𝓝 (d*limitTest x ν a false)) := by
  apply ((cut_law_of_project ha false hlaw hm hae hlocal).const_mul (d:ℝ)).congr
  intro u
  simp only [rateAvg,Function.comp_apply,cutTest,test,Bool.false_eq_true,if_false,
    mul_one,sum_boole,level,N,div_eq_mul_inv,mul_inv_rev,inv_inv]
  ring

theorem weight_law_of_project (ha : 0 < a) (hlaw : ProjectLaw p' ν x)
    (hm : Measurable x) (hae : ∀ᵐ ω ∂ν, Aligned l (x ω))
    (hlocal : ∀ k, Supersolution (F k) l (p' k)) :
    Tendsto (fun u => B d (level a (fieldAt p' u)) (fieldAt p' u)) stages
      (𝓝 (d*limitTest x ν a true)) := by
  apply ((cut_law_of_project ha true hlaw hm hae hlocal).const_mul (d:ℝ)).congr
  intro u
  rw [mass_eq]
  simp only [rateAvg,Function.comp_apply,cutTest,test,if_true,ite_mul,one_mul,zero_mul,
    ← sum_filter,level,N,div_eq_mul_inv,mul_inv_rev,inv_inv]
  ring

theorem cut_law (ha : 0 < a) (w : Bool) (h : Realization F l ν v x p') :
    Tendsto (fun u => rateAvg (cutTest a w ∘ fieldAt p' u)) stages
      (𝓝 (limitTest x ν a w)) :=
  cut_law_of_project ha w h.law h.measurable h.aligned h.localData

theorem size_law (ha : 0 < a) (h : Realization F l ν v x p') :
    Tendsto (fun u => (level a (fieldAt p' u)).card/N (m u.2) d) stages
      (𝓝 (d*limitTest x ν a false)) :=
  size_law_of_project ha h.law h.measurable h.aligned h.localData

theorem weight_law (ha : 0 < a) (h : Realization F l ν v x p') :
    Tendsto (fun u => B d (level a (fieldAt p' u)) (fieldAt p' u)) stages
      (𝓝 (d*limitTest x ν a true)) :=
  weight_law_of_project ha h.law h.measurable h.aligned h.localData


end
end Transition.Field.Fine
#print axioms Transition.Field.Fine.size_law
#print axioms Transition.Field.Fine.weight_law

