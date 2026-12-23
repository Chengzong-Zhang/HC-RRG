import Transition.GeometryLoss
namespace Transition
noncomputable section
open Real Filter Set

def turnTerm (u k σ : ℝ) := 4*u^2 + 4*k*(u-1) + 4*(1-σ)

theorem turn_residual {X u j k σ q E H R : ℝ}
    (hx : 100000000 ≤ X) (hu : 10 ≤ u) (hv : u ≤ 0.001*X)
    (hj : j = u-1+k) (hk : k ∈ Icc (0:ℝ) 1)
    (hσ : σ ∈ Icc (0:ℝ) 1) (hq : |q-2| ≤ 5*u)
    (he : 0 ≤ E) (hee : X*E ≤ 2*u) (herr : |X*(X*E-j)| ≤ 4*u^2)
    (hH : |H| ≤ 400*u^2) (hR : |R| ≤ 250*u^3)
    (eq : 2*H = 4*X^2*u-X^2*q-2*X^2*E+2*X*(q-2*σ)+X*(j-E)*(q-2)-2*R) :
    |X*(q-4*u) - turnTerm u k σ| * X ≤ 3000*u^3 := by
  let D := X*(q-4*u)-turnTerm u k σ
  have h0 : 0 ≤ u := by linarith
  have hp : 0 < X := by linarith
  have hb : |turnTerm u k σ| ≤ 8*u^2 := by
    unfold turnTerm
    rw [abs_le]
    constructor <;> nlinarith [hk.1,hk.2,hσ.1,hσ.2]
  have h1 : 0 ≤ 2+j := by linarith [hk.1]
  have h2 : 2+j ≤ 2*u := by linarith [hk.2]
  have h3 : X/2 ≤ X-(2+j) := by linarith
  have h4 : |(2+j)*turnTerm u k σ| ≤ 16*u^3 := by
    rw [abs_mul,abs_of_nonneg h1]
    linarith only [mul_le_mul h2 hb (abs_nonneg _) (by positivity)]
  have h5 : |X*E*(q-2)| ≤ 10*u^2 := by
    rw [abs_mul,abs_of_nonneg (mul_nonneg hp.le he)]
    linarith only [mul_le_mul hee hq (abs_nonneg _) (by positivity)]
  have hh : D * (X-(2+j)) =
      -2*H-2*(X*(X*E-j))-2*R+(2+j)*turnTerm u k σ-X*E*(q-2) := by
    unfold D turnTerm
    rw [hj] at eq ⊢
    linarith only [eq]
  have hq' : |D * (X-(2+j))| ≤ 1500*u^3 := by
    rw [hh,abs_le]
    have hu3 : 10*u^2 ≤ u^3 := by nlinarith [mul_le_mul_of_nonneg_right hu (sq_nonneg u)]
    constructor <;> linarith only [hu3,(abs_le.mp hH).1,(abs_le.mp hH).2,
      (abs_le.mp hR).1,(abs_le.mp hR).2,(abs_le.mp herr).1,(abs_le.mp herr).2,
      (abs_le.mp h4).1,(abs_le.mp h4).2,(abs_le.mp h5).1,(abs_le.mp h5).2,sq_nonneg u]
  rw [abs_mul,abs_of_nonneg (by linarith : 0 ≤ X-(2+j))] at hq'
  change |D| * X ≤ _
  linarith only [hq',mul_le_mul_of_nonneg_left h3 (abs_nonneg D)]

end
end Transition

