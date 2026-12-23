import Transition.GeometryVacancyFineNearUpper
import Transition.RayleighTiltDerivative
namespace Transition.Field.Fine.Refined
noncomputable section
open Real P8Hardcore Finset Classical Filter Vacancy Band MeasureTheory Empirical
open scoped Topology
attribute [local instance high] Small.stateFintype
set_option maxHeartbeats 680000
variable {d : ℕ} {B δ s t D : ℝ}
  {n : ℕ → ℕ} {G : ∀ k, Graph (n k)} {b : ℕ → ℝ}
  {u : ∀ k, State (G k) → ℝ}

open Local Amp

def gradientEnvelope {m : ℕ} (F : Graph m) (x : ℝ) (f : State F → ℝ) (X : State F) :=
  Angle.rad F (fun _ => exp x) (birthGradient F f) X /
    sqrt ((m:ℝ)*(1+exp x)*gap F (exp x))

def limitBudget (d : ℕ) := 3*(2*(d:ℝ)+1)

structure Mode {m : ℕ} (d : ℕ) (F : Graph m) (x : ℝ) (f : State F → ℝ) : Prop where
  norm : normSq (Transition.law F (exp x)) f = 1
  mean : P8Hardcore.mean (Transition.law F (exp x)) f = 0
  eigen : ∀ X, step (heatBath F (exp x)) f X = (1-gap F (exp x))*f X
  tiny : clockScale (V:=Fin m) x * gap F (exp x) < (m:ℝ)⁻¹

theorem expectation_eq {m : ℕ} (F : Graph m) (x : ℝ) (d : ℕ) (f : State F → ℝ) :
    expectation F d x f = mean (density F x f) (stateSize F) / N m d := by
  unfold expectation mean N fraction
  rw [sum_div]
  apply sum_congr rfl
  intro X _
  simp only [stateSize,div_eq_mul_inv,mul_inv_rev,inv_inv]
  ring

theorem mode_pair {m : ℕ} (F : Graph m) {x : ℝ} (hm : 0 < m)
    (hd : DegreeLE F d) (hx : exp x ≤ 1.05)
    {f : State F → ℝ} (h : Mode d F x f) :
    let g := gradientEnvelope F x f
    normSq (Transition.law F (exp x)) g = 1 ∧
    birthEnergy F (fun _ => exp x) f ≤ limitBudget d ∧
    birthEnergy F (fun _ => exp x) g ≤ limitBudget d ∧
    mean (normalizedTilt (stateSize F) (fun X => (f X)^2) x) (stateSize F) / N m d =
      expectation F d x f ∧
    mean (normalizedTilt (stateSize F) (gradientWeight F f) x) (stateSize F) / N m d =
      expectation F d x g := by
  letI : Nonempty (Fin m) := Fin.pos_iff_nonempty.mp hm
  let γ := (m:ℝ)*(1+exp x)*gap F (exp x)
  have hgap : 0 < gap F (exp x) := by
    rw [Small.gap_bridge]
    exact gap_positive_general F (exp_pos x)
  have hγ : 0 < γ := mul_pos (by positivity) hgap
  have ht := h.tiny
  rw [clockScale,Fintype.card_fin] at ht
  have hsmall : γ ≤ 1 := ht.le.trans (inv_le_one_of_one_le₀ (by exact_mod_cast hm))
  have hu : γ ≤ 1+exp x := hsmall.trans (le_add_of_nonneg_right (exp_nonneg _))
  have he := birth_eigen_of_heatBath F (δ:=gap F (exp x)) (exp_pos x) f h.eigen
  have hD : birthEnergy F (fun _ => exp x) f = γ := by
    rw [← generator_diagonal F _ (fun _ => exp_pos _)]
    calc
      _ = γ*normSq (Transition.law F (exp x)) f := by
        unfold normSq mean
        rw [mul_sum]
        apply sum_congr rfl
        intro X _
        dsimp only
        rw [he]
        unfold γ Transition.law
        ring
      _ = _ := by rw [h.norm,mul_one]
  obtain ⟨h₁,h₂⟩ := normalized_gradient_tilt_energy F hd (exp_pos x) hγ hu f h.norm hD he
  intro g
  refine ⟨h₁,hD.trans_le (hsmall.trans ?_),h₂.trans ?_,?_,?_⟩
  · unfold limitBudget
    linarith only [Nat.cast_nonneg (α:=ℝ) d]
  · exact mul_le_mul_of_nonneg_right (hx.trans (by norm_num)) (by positivity)
  · rw [expectation_eq]
    exact congrArg (fun μ => mean μ (stateSize F) / N m d) (funext (squared_tilt_eq F f x h.norm))
  · rw [expectation_eq]
    exact congrArg (fun μ => mean μ (stateSize F) / N m d)
      (funext fun X => gradient_tilt_eq F f x X hγ hD)

end
end Transition.Field.Fine.Refined
#print axioms Transition.Field.Fine.Refined.mode_pair
