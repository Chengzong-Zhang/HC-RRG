import Transition.GeometryVacancyFieldStarLimit
import Transition.GeometryVacancyFieldRepairError
import Transition.GeometryVacancyFieldDiagonal
namespace Transition.Field
noncomputable section
open Real P8Hardcore Finset Classical Filter Vacancy
variable {C l β : ℝ} {n d : ℕ} {G : Graph n} {H : Finset (Fin n)} {p : Fin n → ℝ}

open Band MeasureTheory
open scoped Topology
variable {q : ℝ} {V : Type} {N : V → Fin d → V} {v : V}
variable {ν : Measure (V → Bool)} [IsProbabilityMeasure ν]
  {m : ℕ → ℕ} {F : ∀ k, Graph (m k)} {s : ∀ k, Fin (m k) → Bool}
  {c : ∀ k, RandomCover N v (F k) (s k)}
  {x : (V → Bool) → Star d} {R : ℕ → ℕ}
variable {p' : ∀ k, Fin (m k) → ℝ} {t : ℝ}

theorem PairLimit.profile (h : PairLimit F p' l q ν x)
    (a : Anchor d l q) (hs : Scale d t)
    (hg : ∀ᶠ k in atTop, Robust d (m k) (F k) ∧ ∀ i, ((F k).neighborSet i).ncard = d)
    (hp : ∀ k i, 0 ≤ p' k i ∧ p' k i ≤ l/(1+l)) :
    (∫ ω, ((x ω).1-q)^2 ∂ν) = 0 ∨
      HasProfile d t (log l) (d*∫ ω, (x ω).1 ∂ν) (power d (-2*(jointKappa 1000/10))) := by
  let u := fun k => repair (F k) l q (p' k)
  have hu (k) := a.repaired (F k) (p:=p' k) (fun i => (hp k i).2)
  have h₁ : Tendsto (fun k => rateAvg (checkCost (F k) l (p' k))) atTop (𝓝 0) := by
    simpa only [integral_zero] using h Prod.fst continuous_fst
  have h₂ : Tendsto (fun k => rateAvg (u k)) atTop (𝓝 (∫ ω, (x ω).1 ∂ν)) :=
    h Prod.snd continuous_snd
  have h₃ : Tendsto (fun k => squareAverage (u k) q) atTop (𝓝 (∫ ω, ((x ω).1-q)^2 ∂ν)) :=
    h (fun y => (y.2-q)^2) (by fun_prop)
  refine diagonal (N₀:=m) (F:=F) (u:=u) hs a.ref (by norm_num : (0:ℝ)<0.1)
    (hg.mono fun _ hk => hk.1) (Eventually.of_forall fun k => (hu k).1)
    (Eventually.of_forall fun k => (hu k).2) ?_ ?_ h₃
  · have hv := h₁.const_mul ((20*d+2*L d+1)*(1+d))
    rw [mul_zero] at hv
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hv ?_ ?_
    · exact Eventually.of_forall fun k =>
        div_nonneg (sum_nonneg fun _ _ => abs_nonneg _) (Nat.cast_nonneg _)
    filter_upwards [hg] with k hk
    rw [rateAvg,← mul_div_assoc]
    exact div_le_div_of_nonneg_right (a.repair_error hk.2 (hp k)) (Nat.cast_nonneg _)
  · apply (h₂.const_mul (d:ℝ)).congr
    intro k
    unfold rateAvg Vacancy.mass
    ring

end
end Transition.Field
#print axioms Transition.Field.PairLimit.profile
