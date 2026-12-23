import Transition.GeometryVacancyFineLaw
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

def Concentrated (d : ℕ) (l : ℝ) (p : Fin n → ℝ) :=
  ∀ H : Finset (Fin n), (∀ i ∈ H, power d (-β)/2 ≤ p i) →
    (∀ i ∉ H, p i ≤ power d (-β)) →
      L d-0.1 ≤ B d H p ∧ Saturated d (l/(1+l)) H p

theorem square (h : ProjectLaw p' ν x) (hq : Reference d l q) :
    Tendsto (fun k => squareAverage (p' k) q) atTop (𝓝 (∫ ω, ((x ω).1-q)^2 ∂ν)) := by
  apply h (fun z => (z-q)^2) 2 (by fun_prop) (by norm_num)
  intro s hs t ht
  rw [show (s-q)^2-(t-q)^2=(s-q+(t-q))*(s-t) by ring,abs_mul]
  apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
  rw [abs_le]
  constructor <;> linarith [hs.1,hs.2,ht.1,ht.2,hq.1,hq.2.1]

theorem mass_law (h : ProjectLaw p' ν x) :
    Tendsto (fun k => Vacancy.mass d (p' k)) atTop (𝓝 (d*∫ ω, (x ω).1 ∂ν)) := by
  have h₀ := h id 1 continuous_id zero_le_one (fun s _ t _ => by simp)
  apply (h₀.const_mul (d:ℝ)).congr
  intro k
  simp only [Function.id_comp,rateAvg,Vacancy.mass]
  ring

theorem concentrate (h : ProjectLaw p' ν x) (hq : Reference d l q)
    (hv : 0 < ∫ ω, ((x ω).1-q)^2 ∂ν)
    (he : ∀ k, Supersolution (F k) l (p' k))
    (hg : ∀ᶠ k in atTop, Focus d (m k) (F k))
    (hm : Tendsto (fun k => totalMismatch (F k) l (p' k)/(m k:ℝ)) atTop (𝓝 0))
    (hθ : 0.4995 ≤ l/(1+l)) (hu : l/(1+l) ≤ 0.5001) :
    ∀ᶠ k in atTop, Concentrated d l (p' k) := by
  have h₁ := hm.const_mul (200*L d)
  have h₂ := hm.const_mul (d:ℝ)
  rw [mul_zero] at h₁ h₂
  filter_upwards [hg,h₁.eventually_lt (square h hq) hv,h₂.eventually (gt_mem_nhds zero_lt_one)]
    with k hk h₃ h₄
  rw [← mul_div_assoc,squareAverage] at h₃
  have h₅ : 200*L d*totalMismatch (F k) l (p' k) < ∑ i, (p' k i-q)^2 := by
    by_contra! h₅
    exact not_le.mpr h₃ (div_le_div_of_nonneg_right h₅ (Nat.cast_nonneg _))
  have h₆ : (d:ℝ)/m k*totalMismatch (F k) l (p' k) ≤ 1 := by
    rw [div_mul_eq_mul_div,mul_div_assoc]
    exact h₄.le
  intro H hin hout
  obtain ⟨hB,hS⟩ := hk l (p' k) (he k) h₆ q hq h₅ H hin hout
  exact ⟨hB,hS hθ hu⟩

end
end Transition.Field.Fine
#print axioms Transition.Field.Fine.concentrate

