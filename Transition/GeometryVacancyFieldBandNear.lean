import Transition.GeometryVacancyFieldBandForm
namespace Transition.Field
noncomputable section
open P8Hardcore Real Finset Classical Filter Vacancy
variable {n d : ℕ} {G : Graph n} {u v : Fin n → ℝ} {γ K : ℝ}

def fee (d : ℕ) (γ K : ℝ) (v : Fin n → ℝ) :=
  γ*(∑ i, v i)/N n d+2000*L d*γ⁻¹*K/(γ*γ)

theorem side_band (hL : 0 ≤ L d) (hK : 0 ≤ K) (hγ : 0 < γ)
    (hc : CriticalCut 1000 γ d G) (c : Control u v K)
    (T : Finset (Fin n)) {t : ℝ} (ht : 0 ≤ t)
    (h : ∀ i ∈ T, γ*(γ*t) < size u v i ∧ size u v i ≤ t)
    (f : Fin n → ℝ) (hf : ∀ i, 0 ≤ f i ∧ f i ≤ |u i|) :
    |form (center d G f) T T| ≤ fee d γ K v*(∑ i ∈ T, price u v i) := by
  have hN : 0 ≤ N n d := by unfold N; positivity
  have hcap (i) (hi : i ∈ T) : 0 ≤ f i ∧ f i ≤ K*t := by
    refine ⟨(hf i).1,(hf i).2.trans ?_⟩
    rw [← c.scaled_abs]
    exact mul_le_mul (c.wt i).2 (h i hi).2 (c.size_bounds i).1 hK
  have h₁ : (∑ i ∈ T, f i)^2 ≤ (∑ i, v i)*(∑ i ∈ T, price u v i) :=
    (pow_le_pow_left₀ (sum_nonneg fun i _ => (hf i).1)
      (sum_le_sum fun i _ => (hf i).2) 2).trans (c.price_cs T)
  have h₂ : t*(∑ i ∈ T, f i) ≤ (∑ i ∈ T, price u v i)/(γ*γ) := by
    rw [le_div_iff₀ (by positivity),mul_sum,sum_mul]
    refine sum_le_sum fun i hi => ?_
    rw [c.price_eq,show t*f i*(γ*γ) = f i*(γ*(γ*t)) by ring]
    exact mul_le_mul (hf i).2 (h i hi).1.le (by positivity) (abs_nonneg _)
  rw [center_form,sq]
  refine (critical_weighted hc T (mul_nonneg hK ht) f f hcap hcap).trans ?_
  have hr := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h₁ hγ.le) hN
  have ha := mul_le_mul_of_nonneg_left h₂ (by positivity : 0 ≤ 2000*L d*γ⁻¹*K)
  unfold fee
  simp only [div_eq_mul_inv] at hr ha ⊢
  linarith only [hr,ha]

theorem near_band (hL : 0 ≤ L d) (hK : 0 ≤ K) (hγ : 0 < γ)
    (hc : CriticalCut 1000 γ d G) (c : Control u v K)
    (T : Finset (Fin n)) (t : ℝ) (ht : 0 ≤ t)
    (h : ∀ i ∈ T, γ*(γ*t) < size u v i ∧ size u v i ≤ t) :
    |form (center d G u) T T| ≤ ∑ i ∈ T, 5*fee d γ K v*price u v i := by
  have hh := side_band hL hK hγ hc c T ht h
  have h₁ := hh (fun i => max (u i) 0)
    (fun i => ⟨le_max_right _ _,max_le (le_abs_self _) (abs_nonneg _)⟩)
  have h₂ := hh (fun i => max (-u i) 0)
    (fun i => ⟨le_max_right _ _,max_le (neg_le_abs _) (abs_nonneg _)⟩)
  have h₃ := hh (fun i => |u i|) (fun i => ⟨abs_nonneg _,le_rfl⟩)
  rw [center_signed,← mul_sum,abs_le]
  constructor <;> linarith only [(abs_le.mp h₁).1,(abs_le.mp h₁).2,
    (abs_le.mp h₂).1,(abs_le.mp h₂).2,(abs_le.mp h₃).1,(abs_le.mp h₃).2]

end
end Transition.Field
#print axioms Transition.Field.near_band
