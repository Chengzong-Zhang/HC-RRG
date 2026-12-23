import Transition.SmallActivityBridgeData
import Transition.RateShellL2
namespace Transition.Table
noncomputable section
open Classical P8Hardcore Finset Filter
open scoped Topology
set_option maxHeartbeats 1000000
variable {V : Type} {B : ℝ}
open Spread Local Band Empirical MeasureTheory
open scoped InnerProductSpace
variable {d : ℕ} {N : V → Fin d → V} {o : V} {T : SimpleGraph V}
  {ν : Measure (Record V)} {C : ℝ} {y : ℕ → ℝ} {l : ℝ}

abbrev Vector (ν : Measure (Record V)) := Lp ℝ 2 ν

def Realizes (ν : Measure (Record V)) (F : V → Record V → ℝ) (x : V → Vector ν) :=
  ∀ i, x i =ᵐ[ν] F i

def Approx (N : V → Fin d → V) (ν : Measure (Record V)) :=
  closure {x : V → Vector ν | ∃ F, ScalarTest N F ∧ Realizes ν F x}

theorem realized_inner {x z : Vector ν} {f g : Record V → ℝ}
    (hf : x =ᵐ[ν] f) (hg : z =ᵐ[ν] g) :
    ⟪x,z⟫_ℝ = ∫ ω, f ω * g ω ∂ν := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hf,hg] with ω h₁ h₂
  rw [h₁,h₂,RCLike.inner_apply']
  rfl

theorem realized_mul {x z : Vector ν} {f g : Record V → ℝ}
    (hf : x =ᵐ[ν] f) (hg : z =ᵐ[ν] g) :
    Integrable (fun ω => f ω * g ω) ν := by
  apply ((Lp.memLp x).integrable_mul (Lp.memLp z)).congr
  filter_upwards [hf,hg] with ω h₁ h₂
  simp only [Pi.mul_apply,h₁,h₂]

theorem Realizes.adjacency {x : V → Vector ν} {F : V → Record V → ℝ}
    (hx : Realizes ν F x) (N : V → Fin d → V) (o : V) :
    (∑ j, ⟪x o, x (N o j)⟫_ℝ) = ∫ ω, neighborProd N o F ω ∂ν := by
  rw [show neighborProd N o F = (fun ω => ∑ j, F o ω * F (N o j) ω) from rfl,
    integral_finset_sum _ fun j _ => realized_mul (hx o) (hx (N o j))]
  exact sum_congr rfl fun j _ => realized_inner (hx o) (hx _)

theorem LimitData.lower_L2 (h : LimitData T N o ν C B y)
    (x : V → Vector ν) (hx : x ∈ Approx N ν) :
    -(C * ⟪x o,x o⟫_ℝ) ≤ ∑ j, ⟪x o,x (N o j)⟫_ℝ := by
  let S := {x : V → Vector ν | -(C * ⟪x o,x o⟫_ℝ) ≤ ∑ j, ⟪x o,x (N o j)⟫_ℝ}
  have hc : IsClosed S := by
    exact isClosed_le ((continuous_const.mul ((continuous_apply o).inner
      (continuous_apply o))).neg) (continuous_finset_sum _ fun j _ =>
        (continuous_apply o).inner (continuous_apply (N o j)))
  apply closure_minimal _ hc hx
  rintro z ⟨F,hF,hz⟩
  change -(C * ⟪z o,z o⟫_ℝ) ≤ ∑ j, ⟪z o,z (N o j)⟫_ℝ
  rw [hz.adjacency,realized_inner (hz o) (hz o)]
  simpa only [sq] using h.lower _ hF

theorem LimitData.lower_realized (h : LimitData T N o ν C B y)
    {x : V → Vector ν} (hx : x ∈ Approx N ν)
    {F : V → Record V → ℝ} (hf : Realizes ν F x) :
    -(C * ∫ ω, F o ω ^ 2 ∂ν) ≤ ∫ ω, neighborProd N o F ω ∂ν := by
  have h' := h.lower_L2 x hx
  rw [hf.adjacency,realized_inner (hf o) (hf o)] at h'
  simpa only [sq] using h'
end
end Transition.Table
#print axioms Transition.Table.LimitData.lower_realized