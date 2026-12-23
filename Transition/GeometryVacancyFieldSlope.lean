import Transition.GeometryMin
import Transition.GeometryScale
namespace Transition.Field
noncomputable section
open Real Filter Set
variable {d : ℕ} {s x b b₁ c : ℝ}

theorem critical_right (hl : 100000000 ≤ L d) (hs : 1.99*L d ≤ s)
    (hb : b ≤ 0.1) (hx : -0.1 ≤ b-x) :
    MonotoneOn (fun t => slope d s t b) (Icc (4/L d) x) := by
  have hL : 0 < L d := by linarith
  have hp : 0 < 4/L d := by positivity
  apply monotoneOn_of_hasDerivWithinAt_nonneg (f' := fun t => slopeX s t b) (convex_Icc _ _)
  · exact fun t ht => (slope_x_deriv d s b (hp.trans_le ht.1)).continuousAt.continuousWithinAt
  · exact fun t ht => (slope_x_deriv d s b (hp.trans_le (interior_subset ht).1)).hasDerivWithinAt
  intro t ht
  obtain ⟨h₁,h₂⟩ := interior_subset ht
  have h₃ := inv_anti₀ hp h₁
  rw [inv_div] at h₃
  have h₄ := logisticD_lower (x := b-t) (by linarith) (by linarith)
  unfold slopeX
  linarith [mul_le_mul_of_nonneg_left h₄ (by linarith : 0 ≤ s)]

theorem critical_slope (hd : 0 < d) (hl : 100000000 ≤ L d) (hs : Scale d s)
    (ht : Turn d s b₁) (hb : b < b₁) (hp : 0 < x) (hx : -0.1 ≤ b-x) :
    L d/3*(b₁-b) ≤ slope d s x b := by
  have hL : 0 < L d := by linarith
  obtain ⟨hlo,hhi,_⟩ := scale_sandwich hd hl hs
  have hu : b₁ ≤ 0.1 := by linarith [ht.2.1,log_le_sub_one_of_pos (by norm_num : (0:ℝ)<1.05)]
  have h₀ : 0 ≤ slope d s x b₁ := by
    rcases le_total x 0.09 with h|h
    · exact turn_nonneg hl hlo hhi ht ⟨hp,h⟩
    have h₁ : 4/L d ≤ x := (div_le_iff₀ hL).mpr (by nlinarith)
    exact (ht.2.2.1 _ ⟨div_le_div_of_nonneg_right (by norm_num) hL.le,le_rfl⟩).trans
      (critical_right hl hlo hu (by linarith : -0.1 ≤ b₁-x) ⟨le_rfl,h₁⟩ ⟨h₁,le_rfl⟩ h₁)
  obtain ⟨t,ht',he⟩ := exists_hasDerivAt_eq_slope (fun z => slope d s x z)
    (fun z => slopeB s x z) hb
    (fun t _ => (slope_b_deriv d s x t).continuousAt.continuousWithinAt)
    (fun t _ => slope_b_deriv d s x t)
  have h₁ := logisticD_lower (x:=t-x) (by linarith [ht'.1]) (by linarith [ht'.2])
  have h₂ : slopeB s x t ≤ -(L d/3) := by
    unfold slopeB
    linarith only [hl,hlo,mul_le_mul_of_nonneg_left h₁ hs.1.le]
  rw [eq_div_iff (sub_pos.mpr hb).ne'] at he
  linarith only [he,h₀,mul_le_mul_of_nonneg_right h₂ (sub_nonneg.mpr hb.le)]

theorem excludes (hd : 0 < d) (hl : 100000000 ≤ L d) (hs : Scale d s)
    (ht : Turn d s b₁) (hc : 0 < c) (hb : b ≤ b₁-power d (-c))
    (hp : 0 < x) (hx : -0.1 ≤ b-x) :
    power d (-2*c) < slope d s x b := by
  have h₁ : 0 < power d (-c) := rpow_pos_of_pos (Nat.cast_pos.mpr hd) _
  have h₂ : power d (-2*c) ≤ power d (-c) :=
    rpow_le_rpow_of_exponent_le (by exact_mod_cast hd : (1:ℝ) ≤ d) (by linarith)
  have h₃ : power d (-c) ≤ b₁-b := by linarith
  refine h₂.trans_lt (?_ : power d (-c) < slope d s x b)
  exact (h₃.trans_lt (lt_mul_of_one_lt_left (h₁.trans_le h₃) (by linarith : 1 < L d/3))).trans_le
    (critical_slope hd hl hs ht (by linarith) hp hx)
end
end Transition.Field
#print axioms Transition.Field.excludes
