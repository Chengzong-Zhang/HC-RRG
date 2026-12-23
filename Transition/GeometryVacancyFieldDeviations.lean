import Transition.GeometryVacancyFieldRadial
import Transition.GeometryVacancyFieldReferenceBounds
namespace Transition.Field
noncomputable section
open Real P8Hardcore Finset Classical Filter Vacancy
variable {C l β : ℝ} {n d : ℕ} {G : Graph n} {H : Finset (Fin n)} {p : Fin n → ℝ}

variable {p₀ : ℝ}

def residualLow (H : Finset (Fin n)) (p : Fin n → ℝ) (p₀ : ℝ) :=
  low (· ∈ H) (fun i => phi p₀ (p i)-phi p₀ p₀)
def residualHigh (H : Finset (Fin n)) (p : Fin n → ℝ) (p₀ : ℝ) :=
  high (· ∈ H) (fun i => phi p₀ (p i)-phi p₀ p₀)
def weightLow (H : Finset (Fin n)) (p : Fin n → ℝ) (p₀ : ℝ) :=
  low (· ∈ H) (fun i => p i+p₀)
def delta (l : ℝ) (p : Fin n → ℝ) (p₀ : ℝ) (i : Fin n) := |z l (p i)-z l p₀|

structure Regime (d : ℕ) (β : ℝ) (G : Graph n) (l : ℝ) (p : Fin n → ℝ) (H : Finset (Fin n))
    (p₀ : ℝ) : Prop where
  wide : Wide d β
  hn : 0 < n
  reg : ∀ i, (G.neighborSet i).ncard = d
  eqs : Equations G l p
  ref : Reference d l p₀
  hin : ∀ i ∈ H, power d (-β)/2 ≤ p i
  out : ∀ i ∉ H, p i ≤ power d (-β)

namespace Regime
variable (a : Regime d β G l p H p₀)
include a

theorem scale : d*p₀ ≤ 1.1*L d ∧ p₀ ≤ power d (-β)/2 ∧ z l p₀ ≤ 1.5*L d :=
  reference_scale a.wide a.eqs.activity a.eqs.bounded a.ref

theorem small_power : power d (-β) ≤ 0.01 := by
  have h : power d (-β) ≤ tiny d β :=
    rpow_le_rpow_of_exponent_le a.wide.one (by linarith [a.wide.pos])
  linarith [a.wide.negligible]

theorem tiny_ref : p₀ ≤ 0.01 := by linarith [a.scale.2.1,a.small_power]

theorem radial_estimates (i : Fin n) :
    let u := residualLow H p p₀
    let v := weightLow H p p₀
    0 ≤ v i ∧ v i ≤ |u i|+2*p₀ ∧ v i ≤ 2*power d (-β) ∧ |u i| ≤ 2*v i ∧
      price u v i ≤ 2*|u i| *delta l p p₀ i ∧
      |u i| *delta l p p₀ i = -(u i)*(z l (p i)-z l p₀) := by
  simp only [residualLow,weightLow,price,low,delta]
  by_cases hi : i ∈ H
  · simp only [if_pos hi,abs_zero,zero_pow (by decide : 2 ≠ (0:ℕ)),zero_div,
      mul_zero,zero_mul,neg_zero,zero_add]
    have hp := a.ref.1
    have ht : 0 < power d (-β) := rpow_pos_of_pos a.wide.hp _
    exact ⟨le_rfl,by positivity,by positivity,le_rfl,le_rfl,trivial⟩
  simp only [if_neg hi]
  obtain ⟨h₁,h₂,h₃,h₄⟩ := radial a.eqs.activity a.ref.1 a.tiny_ref
    (a.eqs.sites i).1 ((a.out i hi).trans a.small_power)
  exact ⟨(add_pos (a.eqs.sites i).1 a.ref.1).le,
    by linarith only [h₁,le_abs_self (p i-p₀)],
    by linarith only [a.out i hi,a.scale.2.1,a.ref.1],h₂,h₃,h₄⟩

theorem control : Control (residualLow H p p₀) (weightLow H p p₀) (2*power d (-β)) :=
  ⟨fun i => ⟨(a.radial_estimates i).1,(a.radial_estimates i).2.2.1⟩,
    fun i => (a.radial_estimates i).2.2.2.1⟩

end Regime
end
end Transition.Field
#print axioms Transition.Field.Regime.control

