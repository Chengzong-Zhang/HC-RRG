import Transition.LayerMoment
import Transition.RelaxedFirstMoment
import Transition.Normalize
import Mathlib.Data.Nat.Choose.Bounds

namespace Transition
noncomputable section
open Classical Real
variable {n d : ℕ}

/-- The saddle-point tilt at s bounds the anchor cost for every integer m. -/
theorem anchor_firstMoment (m : ℕ) (hn : 0 < n) (hd : 0 < d) {s : ℝ} (hs : Scale d s) :
    (n.choose m:ℝ)*exp (-(m:ℝ)^2/(2*N n d)) ≤
      exp (N n d*(s-(m:ℝ)/N n d)*(1+(m:ℝ)/(2*N n d))) := by
  have hN : 0 < N n d := by unfold N; positivity
  have hd' : (0:ℝ) < d := Nat.cast_pos.mpr hd
  have ht := Relaxed.binomial_tilt n m (div_pos hs.1 hd')
  refine (mul_le_mul_of_nonneg_right ht (exp_pos _).le).trans_eq ?_
  rw [← Real.exp_add]
  congr 1
  have hlog : log (s/d) = 1-s/2 := by
    rw [Real.log_div hs.1.ne' hd'.ne']
    have h := (scale_eq hd hs.1).mp hs
    unfold L at h
    linarith only [h]
  rw [hlog, show (n:ℝ)*(s/d) = N n d*s by unfold N; ring]
  field_simp [hN.ne']
  ring

theorem layer_reference_expectation (σ : Bool) (m i : ℕ) {a s : ℝ}
    (hn : 0 < n) (hd : 0 < d) (he : Even (n*d)) (hs : Scale d s) :
    (∑ p : Pairing n d, pairingLayerMass σ m i (exp (a+(i:ℝ)/N n d)) p) /
      Fintype.card (Pairing n d) ≤
      ((n:ℝ)*d+1)^4 *
        exp (N n d*(s-(m:ℝ)/N n d)*(1+(m:ℝ)/(2*N n d))) *
        ((n:ℝ)^i/i.factorial * exp (-(if σ then (i:ℝ)^2 else 0)/(2*N n d)) *
          (1+exp a)^m) := by
  have h := layer_mass_expectation (n:=n) (d:=d) σ m i (exp_nonneg (a+(i:ℝ)/N n d)) hn hd he
  refine h.trans ?_
  rw [← Real.exp_add,show a+(i:ℝ)/N n d+-(i:ℝ)/N n d = a by ring]
  rw [show -((m:ℝ)^2+(if σ then (i:ℝ)^2 else 0))/(2*N n d) =
      -(m:ℝ)^2/(2*N n d) + -(if σ then (i:ℝ)^2 else 0)/(2*N n d) by ring,
    Real.exp_add]
  calc
    _ = ((n:ℝ)*d+1)^4 *
        ((n.choose m:ℝ)*exp (-(m:ℝ)^2/(2*N n d))) *
        ((n.choose i:ℝ)*exp (-(if σ then (i:ℝ)^2 else 0)/(2*N n d)) *
          (1+exp a)^m) := by ring
    _ ≤ _ := by
      apply mul_le_mul
      · exact mul_le_mul_of_nonneg_left (anchor_firstMoment m hn hd hs) (by positivity)
      · refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ (exp_nonneg _)) (by positivity)
        exact Nat.choose_le_pow_div i n
      · positivity
      · positivity

end
end Transition
