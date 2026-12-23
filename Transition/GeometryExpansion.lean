import Transition.GeometryMinError
import Transition.GeometryAlgebra
namespace Transition
noncomputable section
open Real Filter Set
open scoped Topology

set_option maxHeartbeats 600000 in
theorem sigma_expansion {d : ℕ} {s σ b a : ℝ} (hc : SigmaCenter d s σ b a)
    (hu : 10 ≤ Real.log (L d)) :
    |b - (4*Real.log (L d)/L d + turnTerm (Real.log (L d)) (Real.log 2) σ / (L d)^2)| ≤
      3000 * (Real.log (L d))^3 / (L d)^3 := by
  let x := L d
  let u := Real.log x
  let j := correction d
  let q := b*x
  let E := s/2 - x + j
  let H := sigmaSlope d s σ b (2/x) * x^2
  let z := b-2/x
  let R := s*x^2*(h z-1/2-z/4)
  have hx := hc.hl
  have hp : 0 < x := by unfold x; linarith
  have h0 : 0 < u := by change 10 ≤ u at hu; linarith
  have h1 := hc.distance hu
  change |z| * x ≤ 5*u at h1
  have hq : |q-2| ≤ 5*u := by
    rw [show |z| * x = |z*x| by rw [abs_mul,abs_of_pos hp]] at h1
    unfold z at h1
    rw [sub_mul,div_mul_cancel₀ _ hp.ne'] at h1
    exact h1
  have hR : |R| ≤ 250*u^3 := by
    unfold R
    rw [abs_mul,abs_of_pos (mul_pos hc.hs.1 (pow_pos hp 2))]
    have hs := (scale_sandwich hc.hd hx hc.hs).2.1
    have ht := mul_le_mul (mul_le_mul_of_nonneg_right hs (sq_nonneg x))
      (logistic_cubic z) (abs_nonneg _) (by change 0 ≤ 2*x*x^2; positivity)
    change s*x^2*|h z-1/2-z/4| ≤ 2*x*x^2*|z|^3 at ht
    linarith only [ht,pow_le_pow_left₀ (by positivity) h1 3]
  have hH : |H| ≤ 400*u^2 := by
    unfold H
    rw [abs_mul,abs_of_nonneg (sq_nonneg x)]
    exact hc.min_error hu
  have hk : Real.log 2 ∈ Icc (0:ℝ) 1 :=
    ⟨Real.log_nonneg (by norm_num),by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]⟩
  have eq : 2*H = 4*x^2*u-x^2*q-2*x^2*E+2*x*(q-2*σ)+x*(j-E)*(q-2)-2*R := by
    unfold H sigmaSlope slope R z E q j correction u
    rw [Real.log_div (by norm_num) hp.ne']
    change 2*((x- (Real.log 2 - Real.log x) + b - 2/x - s*h (b-2/x)+(1-σ)*(2/x))*x^2) =
      4*x^2*Real.log x-x^2*(b*x)-2*x^2*(s/2-x+(Real.log x-1+Real.log 2)) +
      2*x*(b*x-2*σ)+x*((Real.log x-1+Real.log 2)-(s/2-x+(Real.log x-1+Real.log 2)))*
      (b*x-2)-2*(s*x^2*(h (b-2/x)-1/2-(b-2/x)/4))
    field_simp
    ring
  obtain ⟨he,hee,herr⟩ := scale_series hc.hd hx hu hc.hs
  have ht := turn_residual hx hu (log_large hx) rfl hk hc.hσ hq he hee herr hH hR eq
  let B := turnTerm u (Real.log 2) σ
  change |x*(q-4*u)-B| * x ≤ 3000*u^3 at ht
  change |b-(4*u/x+B/x^2)| ≤ 3000*u^3/x^3
  have ha : |b-(4*u/x+B/x^2)| * x^2 = |x*(q-4*u)-B| := by
    rw [show |b-(4*u/x+B/x^2)| * x^2 = |(b-(4*u/x+B/x^2))*x^2| by
      rw [abs_mul,abs_of_nonneg (sq_nonneg x)]]
    congr 1
    unfold q
    field_simp
    ring
  rw [le_div_iff₀ (by positivity),show x^3 = x^2*x by ring,← mul_assoc,ha]
  exact ht

def TurnExpansion : Prop :=
  ∀ᶠ d : ℕ in atTop, ∀ s, Scale d s → ∀ σ b,
    (σ = 1 ∧ Turn d s b ∨ σ = 0 ∧ RelaxTurn d s b) →
    let u := Real.log (L d)
    |b - (4*u/L d + (4*u^2+4*Real.log 2*(u-1)+4*(1-σ))/(L d)^2)| ≤ 3000*u^3/(L d)^3

theorem turn_expansion_proved : TurnExpansion := by
  filter_upwards [large_degree,(Real.tendsto_log_atTop.comp geom_log).eventually
    (eventually_ge_atTop 10)] with d hd hu s hs σ b hb
  obtain ⟨a,ha⟩ := sigma_exists hd.1 hd.2 hs hb
  exact sigma_expansion ha hu

end
end Transition
#print axioms Transition.turn_expansion_proved

