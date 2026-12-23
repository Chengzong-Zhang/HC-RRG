import Transition.GeometryCritical

namespace Transition
open Real Filter Finset P8Hardcore
noncomputable section
open Classical
variable {n d : ℕ}

def rateAvg (x : Fin n → ℝ) : ℝ := (∑ i, x i)/n

def rateAdj (G : Graph n) (x : Fin n → ℝ) (i : Fin n) : ℝ :=
  ∑ j, adjacencyEntry G i j*x j

/-- R2 (rate:cut), with the same graph event for every bound and every pair of fields. -/
def RateCut (d n : ℕ) (G : Graph n) : Prop :=
  let t := 1/(L d)^4
  ∀ a : ℝ, 0 ≤ a → ∀ x y : Fin n → ℝ,
    (∀ i, 0 ≤ x i ∧ x i ≤ a) → (∀ i, 0 ≤ y i ∧ y i ≤ a) →
    |rateAvg (fun i => x i*rateAdj G y i)-d*rateAvg x*rateAvg y| ≤
      t*d*rateAvg x*rateAvg y + 1000*(L d/t)*a*(rateAvg x+rateAvg y)

theorem rate_cut_of_critical {G : Graph n}
    (hc : CriticalCut 1000 (1/(L d)^4) d G) : RateCut d n G := by
  intro a ha x y hx hy
  have h := critical_weighted hc univ ha x y (fun i _ => hx i) (fun i _ => hy i)
  dsimp only at h
  have H := div_le_div_of_nonneg_right h (Nat.cast_nonneg n : 0 ≤ (n:ℝ))
  rw [show ∀ a : ℝ, |a|/(n:ℝ) = |a/(n:ℝ)| by
    intro a; rw [abs_div,abs_of_nonneg (Nat.cast_nonneg n : 0 ≤ (n:ℝ))]] at H
  unfold rateAvg rateAdj
  simp only [N,div_eq_mul_inv,mul_inv_rev,inv_inv] at H ⊢
  convert H using 1
  · congr 1
    ring
  · ring

theorem rate_critical_whp :
    ∀ᶠ d in atTop, WithHighProbabilityDegree d
      (fun _ G => CriticalCut 1000 (1/(L d)^4) d G) := by
  filter_upwards [large_degree] with d hd
  have hL : 1 ≤ L d := by linarith [hd.2]
  have hL' : 0 < L d := by linarith
  exact critical_cut_whp hL hd.1 (by positivity)
    (div_le_self (by norm_num) (one_le_pow₀ hL))

theorem rate_cut_whp :
    ∀ᶠ d in atTop, WithHighProbabilityDegree d (RateCut d) := by
  filter_upwards [rate_critical_whp] with d h
  exact whp_pair h h (fun _ _ _ hc _ => rate_cut_of_critical hc)

end
end Transition
#print axioms Transition.rate_cut_of_critical
#print axioms Transition.rate_cut_whp
