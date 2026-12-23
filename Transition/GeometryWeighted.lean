import Transition.GeometryLevel

namespace Transition
open P8Hardcore Finset Classical
noncomputable section
variable {n d : ℕ} {C t M : ℝ} {G : Graph n}

/-- R2 (cr:cut), with d/n written as 1/N. -/
def CriticalCut (C t : ℝ) (d : ℕ) (G : Graph n) :=
  ∀ U V : Finset (Fin n),
    |cutCount G U V-(U.card:ℝ)*V.card/N n d| ≤
      t*U.card*V.card/N n d + C*L d*t⁻¹*(U.card+(V.card:ℝ))

/-- R2 (cr:weighted) after multiplication by n. Coordinates may vanish. -/
theorem critical_weighted (hcut : CriticalCut C t d G) (T : Finset (Fin n))
    (hM : 0 ≤ M) (x y : Fin n → ℝ)
    (hx : ∀ i ∈ T, 0 ≤ x i ∧ x i ≤ M) (hy : ∀ i ∈ T, 0 ≤ y i ∧ y i ≤ M) :
    let X := ∑ i ∈ T, x i
    let Y := ∑ j ∈ T, y j
    |(∑ i ∈ T, x i*(∑ j ∈ T, adjacencyEntry G i j*y j))-X*Y/N n d| ≤
      t*X*Y/N n d + C*L d*t⁻¹*M*(X+Y) := by
  intro X Y
  let B := C*L d*t⁻¹
  have hlo := cut_weighted (ρ:=(1-t)/N n d) (B:=B) T x y (adjacencyEntry G) hx hy hM
    (fun U _ V _ => by
      have h := (abs_le.mp (hcut U V)).1
      unfold B
      unfold cutCount at h
      simp only [div_eq_mul_inv] at h ⊢
      linarith only [h])
  have hhi := cut_weighted (ρ:=-(1+t)/N n d) (B:=B) T x y (fun i j => -adjacencyEntry G i j)
    hx hy hM (fun U _ V _ => by
      have h := (abs_le.mp (hcut U V)).2
      unfold B
      unfold cutCount at h
      simp only [sum_neg_distrib]
      simp only [div_eq_mul_inv] at h ⊢
      linarith only [h])
  simp only [neg_mul,mul_neg,sum_neg_distrib] at hhi
  dsimp only [B] at hlo hhi
  unfold X Y
  simp only [div_eq_mul_inv] at hlo hhi ⊢
  exact abs_le.mpr ⟨by linarith only [hlo],by linarith only [hhi]⟩

theorem joint_weighted_of_cut (hC : 1 ≤ C) (hcut : CriticalCut C (1/2) d G) :
    JointWeightedLower C d G := by
  intro T v hv X
  have ha : 0 < jointSmall C := by
    have hc : 0 < C+1 := by linarith
    unfold jointSmall
    positivity
  have h := critical_weighted hcut T (by positivity : 0 ≤ 2*jointSmall C) v v hv hv
  dsimp only at h
  unfold X
  rw [show ((1:ℝ)/2)⁻¹ = 2 by norm_num] at h
  simp only [div_eq_mul_inv] at h ⊢
  linarith only [(abs_le.mp h).1]

end
end Transition
#print axioms Transition.joint_weighted_of_cut
