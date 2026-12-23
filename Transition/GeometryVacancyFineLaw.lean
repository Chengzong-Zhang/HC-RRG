import Transition.GeometryVacancyFineFocus
import Transition.GeometryVacancyFieldSection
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

def ProjectLaw (p : ∀ k, Fin (m k) → ℝ) (ν : Measure (V → Bool)) (x : (V → Bool) → Band.Star d) :=
  ∀ (f : ℝ → ℝ) (C : ℝ), Continuous f → 0 ≤ C →
    (∀ s ∈ Set.Icc (0:ℝ) 1, ∀ t ∈ Set.Icc (0:ℝ) 1, |f s-f t| ≤ C*|s-t|) →
    Tendsto (fun k => rateAvg (f ∘ p k)) atTop (𝓝 (∫ ω, f (x ω).1 ∂ν))

def fixed (G : Graph n) (l q : ℝ) (p : Fin n → ℝ) :=
  project G l (repair G l q p)

theorem law_bound (e : LocalData G l p) (f : ℝ → ℝ) {C : ℝ} (hc : 0 ≤ C)
    (hf : ∀ s ∈ Set.Icc (0:ℝ) 1, ∀ t ∈ Set.Icc (0:ℝ) 1, |f s-f t| ≤ C*|s-t|) :
    |rateAvg (f ∘ project G l p)-rateAvg (f ∘ p)| ≤ C*(totalMismatch G l p/(n:ℝ)) := by
  rw [rateAvg,rateAvg,← sub_div,← sum_sub_distrib,abs_div,abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) n),
    ← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  rw [totalMismatch,mul_sum]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => ?_)
  have hp : p i ≤ 1 := by linarith [(e.range i).2]
  obtain ⟨h₁,h₂,h₃,_⟩ := e.projection i
  refine (hf _ ⟨h₁.le,h₂.trans hp⟩ _ ⟨(e.sites i).1.le,hp⟩).trans ?_
  rw [abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr h₂)]
  exact mul_le_mul_of_nonneg_left h₃ hc

theorem law (h : PairLimit F p' l q ν x)
    (a : Anchor d l q)
    (hg : ∀ᶠ k in atTop, ∀ i, ((F k).neighborSet i).ncard = d)
    (hp : ∀ k i, 0 ≤ p' k i ∧ p' k i ≤ l/(1+l)) :
    let u := fun k => fixed (F k) l q (p' k)
    ProjectLaw u ν x ∧ (∀ k, Supersolution (F k) l (u k)) ∧
    Tendsto (fun k => totalMismatch (F k) l (u k)/(m k:ℝ)) atTop (𝓝 0) := by
  intro u
  let y := fun k => repair (F k) l q (p' k)
  have hu (k) := a.repaired (F k) (p:=p' k) (fun i => (hp k i).2)
  have h₁ : Tendsto (fun k => rateAvg (checkCost (F k) l (p' k))) atTop (𝓝 0) := by
    simpa only [integral_zero] using h Prod.fst continuous_fst
  have h₂ : Tendsto (fun k => totalMismatch (F k) l (y k)/(m k:ℝ)) atTop (𝓝 0) := by
    have hv := h₁.const_mul ((20*d+2*L d+1)*(1+d))
    rw [mul_zero] at hv
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hv ?_ ?_
    · exact Eventually.of_forall fun k =>
        div_nonneg (sum_nonneg fun _ _ => abs_nonneg _) (Nat.cast_nonneg _)
    filter_upwards [hg] with k hk
    rw [rateAvg,← mul_div_assoc]
    exact div_le_div_of_nonneg_right (a.repair_error hk (hp k)) (Nat.cast_nonneg _)
  refine ⟨?_,fun k => (hu k).1.projected,?_⟩
  · intro f C hf hc hC
    have hy : Tendsto (fun k => rateAvg (f ∘ y k)) atTop (𝓝 (∫ ω, f (x ω).1 ∂ν)) :=
      h (f ∘ Prod.snd) (hf.comp continuous_snd)
    have h₃ := h₂.const_mul C
    rw [mul_zero] at h₃
    have h₄ : Tendsto (fun k => rateAvg (f ∘ u k)-rateAvg (f ∘ y k)) atTop (𝓝 0) := by
      refine squeeze_zero_norm (fun k => ?_) h₃
      rw [Real.norm_eq_abs]
      exact law_bound (hu k).1 f hc hC
    have hh := h₄.add hy
    rw [zero_add] at hh
    exact hh.congr (fun _ => sub_add_cancel _ _)
  · have hv := h₂.const_mul (2+2*d/(0.1:ℝ))
    rw [mul_zero] at hv
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hv ?_ ?_
    · exact Eventually.of_forall fun k =>
        div_nonneg (sum_nonneg fun _ _ => abs_nonneg _) (Nat.cast_nonneg _)
    filter_upwards [hg] with k hk
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right (project_error (hu k).1 hk (by norm_num : (0:ℝ)<0.1)
      (hu k).2) (Nat.cast_nonneg _)

end
end Transition.Field.Fine
#print axioms Transition.Field.Fine.law

