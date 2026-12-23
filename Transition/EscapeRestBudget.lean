import Transition.EscapeEntropy
import Transition.GeometryScale

namespace Transition.EscapeMarks
noncomputable section
open Real Finset Classical
variable {n d m h y : ℕ} {s : ℝ}

def floorSize (s : ℝ) (n d : ℕ) := ⌊(s-exp (-0.33*L d))*N n d⌋₊

structure RestRange (s : ℝ) (n d m : ℕ) : Prop where
  lo : (s - exp (-0.33*L d))*N n d - 1 ≤ m
  hi : (m:ℝ) ≤ 2*L d*N n d
  near : 1.96*L d*N n d ≤ m
  small : m < n

theorem restRange (hn : 0 < n) (hd : 0 < d) (hs : Scale d s)
    (hL : 100000000 ≤ L d) (hbig : 2*L d < (d:ℝ))
    (hN : 1 ≤ exp (-0.33*L d)*N n d) :
    RestRange s n d (floorSize s n d) := by
  have hN' : 0 < N n d := by unfold N; positivity
  obtain ⟨hl,hh,_⟩ := scale_sandwich hd hL hs
  have he : exp (-0.33*L d) ≤ 1 := exp_le_one_iff.mpr (by linarith)
  have ha : 0 ≤ s-exp (-0.33*L d) := by linarith
  have hb := Nat.lt_floor_add_one ((s-exp (-0.33*L d))*N n d)
  have hc := Nat.floor_le (mul_nonneg ha hN'.le)
  have hu := hc.trans (mul_le_mul_of_nonneg_right
    ((sub_le_self s (exp_nonneg _)).trans hh) hN'.le)
  unfold floorSize
  refine ⟨by linarith,hu,?_,?_⟩
  · have h : 1.96*L d ≤ s-2*exp (-0.33*L d) := by linarith
    linarith only [hN,hb,mul_le_mul_of_nonneg_right h hN'.le]
  · have h := hu.trans_lt (mul_lt_mul_of_pos_right hbig hN')
    rw [N,mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hd.ne')] at h
    exact_mod_cast h

theorem rest_density (hn : 0 < n) (hd : 0 < d)
    (S H : Finset (Fin n)) (hr : RestRange s n d S.card)
    (hh : (H.card:ℝ) ≤ 0.06*L d*N n d) :
    1.9*L d*n ≤ ((S \ H).card:ℝ)*d := by
  have hc : (S.card:ℝ) ≤ (S \ H).card+(H.card:ℝ) := by
    have hb := card_le_card_sdiff_add_card (s:=S) (t:=H)
    exact_mod_cast hb
  have h : 1.9*L d*N n d ≤ ((S \ H).card:ℝ) := by linarith [hr.near]
  rw [N,← mul_div_assoc,div_le_iff₀ (by positivity : (0:ℝ) < d)] at h
  exact h

def restBase (n d m y : ℕ) :=
  (((n:ℝ)*d+1)^2 * exp (-1.85*L d*y)) *
  (((n:ℝ)*d+1)^4 * exp (-(m:ℝ)^2/(2*N n d)))

theorem rest_budget (hn : 0 < n) (hd : 0 < d) (hs : Scale d s)
    (hL : 1000000 ≤ L d) (hN : 1 ≤ exp (-0.33*L d)*N n d)
    (hr : RestRange s n d m) (hh : (h:ℝ) ≤ 3*y) (hy : eps d * N n d ≤ y) :
    (n.choose m:ℝ)*(m.choose h*((n.choose y:ℝ)*restBase n d m y)) ≤
      ((n:ℝ)*d+1)^6 * exp (-(0.01*L d*eps d*N n d)) := by
  have hY := entropy_Y hd hL hy
  have hH := entropy_H hL hr.hi hh hy
  have hS := entropy_S hn hd hs hL hN hr.hi hr.lo hy
  have ht := mul_le_mul (mul_le_mul hS hH (by positivity) (by positivity)) hY
    (by positivity) (by positivity)
  refine le_trans (le_of_eq ?_) ((mul_le_mul_of_nonneg_right ht
    (by positivity : 0 ≤ ((n:ℝ)*d+1)^6 * exp (-1.85*L d*y))).trans ?_)
  · unfold restBase
    ring
  · rw [← exp_add,← exp_add,mul_left_comm,← exp_add]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    rw [exp_le_exp]
    linarith only [mul_le_mul_of_nonneg_left hy (by linarith : 0 ≤ L d)]

end
end Transition.EscapeMarks
#print axioms Transition.EscapeMarks.rest_budget
