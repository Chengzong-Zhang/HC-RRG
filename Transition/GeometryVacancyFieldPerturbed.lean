import Transition.GeometryVacancyFieldApprox
namespace Transition.Field
noncomputable section
open Real P8Hardcore Finset Classical Filter Vacancy
variable {C l β : ℝ} {n d : ℕ} {G : Graph n} {H : Finset (Fin n)} {p : Fin n → ℝ}
theorem approx_mass (r : Ready d β) (e : LocalData G l p) (hn : 0 < n) (hm : (d:ℝ)/n*totalMismatch G l p ≤ 1)
    (hc : CriticalCut 1000 (tiny d β) d G) (ha : ∀ i ∉ H, p i ≤ power d (-β)) :
    M d H p ≤ 2*L d := by
  have hD : 0 ≤ power d (-β) := rpow_nonneg r.hp.le _
  have hr := low_range e.range (A:=(· ∈ H)) ha hD
  have h := scaled_cut r.hd hn hc hD _ _ hr hr
  have hh := (abs_le.mp h).1
  have he : power d (-β) = tiny d β*tiny d β := by
    unfold tiny power
    rw [← rpow_add r.hp]
    congr 1
    ring
  rw [he,mul_assoc (1000*L d) _ (tiny d β*tiny d β),inv_mul_cancel_left₀ r.ht.ne'] at hh
  let m := low (· ∈ H) p
  let X := M d H p
  change -(tiny d β*X*X+1000*L d*tiny d β*(X+X)) ≤
    Vacancy.mass d (fun i => m i*row G m i)-X*X at hh
  have hu : Vacancy.mass d (fun i => m i*row G m i) ≤ L d*X+1+ (d:ℝ)/n*totalMismatch G l p := e.low_average r hn H
  change X ≤ 2*L d
  by_contra! hbad
  have hl : 0 < L d := by linarith [r.hL]
  have hx : 0 < X := by linarith
  linarith only [hh,hu,hm,mul_le_mul_of_nonneg_right r.negligible (sq_nonneg X),
    mul_le_mul_of_nonneg_right r.negligible (mul_pos hl hx).le,
    mul_lt_mul_of_pos_right hbad hx,mul_lt_mul_of_pos_left hbad hl,
    (show 100 ≤ L d^2 by nlinarith [r.logbig])]

variable {p₀ : ℝ}
structure Perturbed (d : ℕ) (β : ℝ) (G : Graph n) (l : ℝ) (p : Fin n → ℝ) (H : Finset (Fin n))
    (p₀ : ℝ) : Prop where
  wide : Wide d β
  hn : 0 < n
  reg : ∀ i, (G.neighborSet i).ncard = d
  eqs : LocalData G l p
  ref : Reference d l p₀
  hin : ∀ i ∈ H, power d (-β)/2 ≤ p i
  out : ∀ i ∉ H, p i ≤ power d (-β)

namespace Perturbed
variable (a : Perturbed d β G l p H p₀)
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

end Perturbed
end
end Transition.Field
#print axioms Transition.Field.Perturbed.control


