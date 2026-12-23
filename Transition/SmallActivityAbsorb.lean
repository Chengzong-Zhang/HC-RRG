import Transition.SmallActivityParameters
namespace Transition.Amp
open P8Hardcore Finset Real
noncomputable section
open Classical
set_option maxHeartbeats 800000

theorem absorb {d : ℕ} {γ L τ W α ζ : ℝ} (hp : Parameters d γ L τ W α ζ)
    (hγ : 0 < γ) (hl : 0 < L) {e h f t l c : ℝ} (he : 0 ≤ e) (hc : 0 ≤ c)
    (h0 : e+h ≤ f+1.05*d*e)
    (h1 : γ*e ≤ t + 1.05*d*τ*e + lostFactor d γ τ*l + crossFactor ζ W*c)
    (h2 : t ≤ f + iw d W * (h + e))
    (h3 : l ≤ tailFactor L α * (e+h))
    (h4 : geomFactor α W * c ≤ e) :
    γ/2 * e ≤ f := by
  have hg := mul_nonneg hγ.le he
  by_cases hb : e+h ≤ budget d γ * e
  · have hw : 0 ≤ iw d W := by unfold iw; positivity
    have ht := (tail_pos hl hp.a hp.a').le
    have ht' : 0 ≤ lostFactor d γ τ := by
      have := hp.t
      unfold lostFactor
      positivity
    have h2' : t ≤ f + γ/8 * e := by
      refine h2.trans (add_le_add le_rfl ?_)
      rw [add_comm]
      exact (mul_le_mul_of_nonneg_left hb hw).trans
        (by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hp.ims he)
    have h3' : lostFactor d γ τ*l ≤ γ/8 * e := by
      refine (mul_le_mul_of_nonneg_left (h3.trans
        (mul_le_mul_of_nonneg_left hb ht)) ht').trans ?_
      rw [← mul_assoc (tailFactor L α),← mul_assoc]
      exact mul_le_mul_of_nonneg_right hp.lost he
    have h4' : crossFactor ζ W*c ≤ γ/8 * e := by
      refine (mul_le_mul_of_nonneg_right hp.cross hc).trans ?_
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left h4 (by positivity)
    linarith only [h1,h2',h3',h4',mul_le_mul_of_nonneg_right hp.adj he]
  unfold budget at hb
  linarith
end
end Transition.Amp
#print axioms Transition.Amp.absorb
