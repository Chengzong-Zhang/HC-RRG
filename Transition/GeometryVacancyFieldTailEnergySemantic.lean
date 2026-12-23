import Transition.GeometryVacancyFieldTailEnergyBound
import Transition.GeometryVacancyFieldTailSoloMass
import Transition.GeometryVacancyFieldTailConcentration

namespace Transition.Band
noncomputable section
open Classical Filter Finset MeasureTheory Real P8Hardcore Vacancy
open scoped Topology

/-- Frozen §6, lines 1786–1829. All quantities refer to one tail star.
The Friedman graph event enters only the exact variance conclusion. -/
def TailResidualEstimates : Prop :=
  ∀ {V : Type} {d : ℕ} {N : V → Fin d → V} {v : V}
    {n : ℕ → ℕ} {F : ∀ k, Graph (n k)} {s : ∀ k, Fin (n k) → Bool}
    {c : ∀ k, RandomCover N v (F k) (s k)}
    {ν : Measure (V → Bool)} [IsProbabilityMeasure ν]
    {l β q τ : ℝ} {R : ℕ → ℕ} {x : (V → Bool) → Star d},
    CoverLimit N v c ν id →
    (∀ w j, ∃ k, N (N w j) k = w) →
    Field.Wide d β → 0 < l → l ≤ 1.05 →
    Field.Reference d l q → power d (-β)/2 ≤ τ → τ ≤ power d (-β) →
    (∀ᶠ k in atTop, 0 < n k) →
    (∀ᶠ k in atTop, CriticalCut 1000 (Field.gamma d β) d (F k)) →
    (∀ᶠ k in atTop, ∀ i, ((F k).neighborSet i).ncard = d) →
    (∀ᶠ k in atTop, UniqueExpansion (β/100) d (n k) (F k)) →
    Measurable x → (∀ᵐ ω ∂ν, Aligned l (x ω)) → (∀ᵐ ω ∂ν, Nonatom τ (x ω)) →
    (∀ᵐ ω ∂ν, Tendsto (fun k => msgStar N v ω l (R k)) atTop (𝓝 (x ω))) →
    (d:ℝ)*(∫ ω, lower τ (x ω).1 ∂ν) ≤ 2*L d →
    let r := fun ω => lowResidual q τ (x ω).1
    let Ar := fun ω => ∑ j, lowResidual q τ ((x ω).2 j)
    let E := ∫ ω, (r ω)^2/lowWeight q τ (x ω).1 ∂ν
    let D := ∫ ω, |r ω| * |Field.z l (x ω).1-Field.z l q| ∂ν
    let P := ∫ ω, highIndicator τ (x ω).1 ∂ν
    let C := (d:ℝ)*(∫ ω, r ω ∂ν)
    let A := power d (-(β/1000))
    let W := ∫ ω, lowWeight q τ (x ω).1 ∂ν
    let U := fun ω => (x ω).1 ≤ τ ∧ (∑ j, highIndicator τ ((x ω).2 j)) = 1
    Neg.neg (∫ ω, r ω*Ar ω ∂ν) ≤ A*D ∧
    E ≤ 100*L d*P ∧
    ((d:ℝ)*P ≤ 2*y d β →
      (0.9*(d:ℝ)*P ≤ ∫ ω, if U ω then 1 else 0 ∂ν) ∧
      (d:ℝ)*(∫ ω, |r ω| ∂ν) ≤ (d:ℝ)*√(W*E) ∧
      (d:ℝ)*√(W*E) ≤ 20*L d*√((d:ℝ)*P) ∧
      (d:ℝ)*(∫ ω, |r ω| ∂ν) ≤ A) ∧
    ((∀ᶠ k in atTop, ∀ y : Fin (n k) → ℝ,
      (∑ i, ((∑ j, if (F k).Adj i j then y j else 0)-(d:ℝ)*((∑ j, y j)/(n k:ℝ)))^2)
        ≤ 9*(d:ℝ)*(∑ j, (y j)^2)) →
      (∫ ω, (Ar ω-C)^2 ∂ν) ≤ 9*(d:ℝ)*(∫ ω, (r ω)^2 ∂ν) ∧
        (∫ ω, (Ar ω-C)^2 ∂ν) ≤ 1800*(d:ℝ)*power d (-β)*L d*P ∧
        (∫ ω, if Field.gamma d β < |Ar ω-C| then (1:ℝ) else 0 ∂ν) ≤ A*(d:ℝ)*P ∧
        ((d:ℝ)*P ≤ 2*y d β →
          (0.9-A)*(d:ℝ)*P ≤ ∫ ω, if U ω ∧ |Ar ω| ≤ 2*A then 1 else 0 ∂ν))

theorem tail_residual_estimates_proved : TailResidualEstimates := by
  intro V d N v n F s c ν hν l β q τ R x h rev wide hl hl' hq hτ hτ' hn hc hreg he
    hx ha hno hlim hM r Ar E D P C A W U
  have hEr := h.tail_radial_energy rev wide hl hl' hq hτ hτ' hc hreg hx ha hno hlim hM
  have hD : 0 ≤ D := integral_nonneg fun _ => mul_nonneg (abs_nonneg _) (abs_nonneg _)
  have hcoeff : 120152*Field.gamma d β*L d ≤ power d (-(β/1000)) := by
    have hh := wide.budget (show -β/4+β/1000 ≤ -(β/1000) by linarith [wide.pos])
    have hL : 120152*L d ≤ 100000*(L d)^2 := by
      nlinarith [wide.logbig,mul_nonneg (by linarith [wide.hL] : 0 ≤ L d)
        (show 0 ≤ L d-2 by linarith [wide.logbig])]
    have hp : 0 ≤ Field.gamma d β := (Field.gamma_small wide).1.le
    exact (show 120152*Field.gamma d β*L d = 120152*L d*Field.gamma d β by ring).le.trans
      ((mul_le_mul_of_nonneg_right hL hp).trans hh)
  have hSolo := h.tail_solo_mass rev wide.toReady.hd hn he hno hlim
  have hMoment := tail_residual_first_moment wide hl hl' hq hτ hτ' hx ha hM hEr.2
  refine ⟨hEr.1.trans (mul_le_mul_of_nonneg_right hcoeff hD),hEr.2,?_,?_⟩
  · intro hp
    exact ⟨hSolo hp,hMoment hp⟩
  · intro hF
    have hqτ := ((Field.reference_scale wide hl hl' hq).2.1).trans hτ
    have hv := h.tail_residual_variance rev wide hx hn hF hl hq.1 hqτ hτ' ha hno hlim hEr.2
    have hb := tail_residual_outlier wide hl hq.1 hqτ hτ' hx ha hv.2
    exact ⟨hv.1,hv.2,hb,fun hp => tail_solo_concentration wide hx (hMoment hp).2.2 (hSolo hp) hb⟩

end
end Transition.Band

#print axioms Transition.Band.tail_residual_estimates_proved
