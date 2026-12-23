import Transition.GeometryVacancyFineNearDensity
namespace Transition.Field.Fine.Refined
noncomputable section
open Real P8Hardcore Finset Classical Filter Vacancy
variable {n d : ℕ} {G : Graph n} {S T : Finset (Fin n)}
variable {l s θ : ℝ} {p : Fin n → ℝ} {H : Finset (Fin n)}
variable {a b t u v D : ℝ}


def trial (d : ℕ) (G : Graph n) (H Y : Finset (Fin n)) (p : Fin n → ℝ) (i : Fin n) :=
  crop d G H p i * min (degreeInto G Y i:ℝ) (20*L d)

namespace Scene
variable (W : Scene d G l s H p)
include W


theorem admissible_hit (Y : Finset (Fin n)) : admissible d (trial d G H Y p) := by
  have hl := W.q.big
  have hL : 0 ≤ L d := by linarith
  have h₁ (i) : 0 ≤ trial d G H Y p i ∧
      trial d G H Y p i ≤ 20*L d * crop d G H p i := by
    refine ⟨mul_nonneg (W.R_bounds i).1 (le_min (by positivity) (by positivity)),?_⟩
    unfold trial
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right (min_le_right _ _) (W.R_bounds i).1
  refine ⟨fun i => ⟨(h₁ i).1,?_⟩,?_,?_⟩
  · refine ((h₁ i).2.trans (mul_le_mul_of_nonneg_left (W.R_bounds i).2 (by positivity))).trans ?_
    simpa only [pow_one] using W.q.absorb (by decide : 1 ≤ 22)
      (by norm_num : (20:ℝ) ≤ 1000000000) (by norm_num : (0.0001:ℝ) ≤ 0.247-0.245)
  · have h := avg_mono d (fun i => (h₁ i).2)
    rw [avg_mul] at h
    exact (h.trans (mul_le_mul_of_nonneg_left W.crop_bound (by positivity))).trans
      (by nlinarith only [hl,hL])
  · have h := avg_mono d (fun i => pow_le_pow_left₀ (h₁ i).1 (h₁ i).2 2)
    simp only [mul_pow,avg_mul] at h
    refine (h.trans (mul_le_mul_of_nonneg_left W.crop_mean.2 (by positivity))).trans ?_
    convert W.q.absorb (by decide : 2 ≤ 22)
      (by norm_num : (400:ℝ) ≤ 1000000000) (by norm_num : (0.0001:ℝ) ≤ 0.492-0.489) using 1
    ring

theorem hit (Y : Finset (Fin n)) :
    factor d l H p*(avg d (trial d G H Y p)-2*power d (-0.244)) ≤
      (∑ i ∈ Y, row G (Field.low (· ∈ H) p) i)/N n d := by
  rw [row_symm]
  change _ ≤ avg d (fun i => (degreeInto G Y i:ℝ)*Field.low (· ∈ H) p i)
  apply W.weighted_lower (W.admissible_hit Y)
  intro i
  let A := min (degreeInto G Y i:ℝ) (20*L d)
  have ha : 0 ≤ A := le_min (Nat.cast_nonneg _) (by have := zero_le_one.trans W.q.hl; positivity)
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (show A ≤ (degreeInto G Y i:ℝ) from min_le_left _ _) (W.m_bounds i).1)
  convert mul_le_mul_of_nonneg_left (W.pointwise_lower i) ha using 1
  unfold A trial
  ring


end Scene
end
end Transition.Field.Fine.Refined

#print axioms Transition.Field.Fine.Refined.Scene.hit
