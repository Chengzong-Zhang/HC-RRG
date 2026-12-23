import Transition.WeakSpectralRectangle
import Mathlib.Data.Int.Interval

namespace Transition.WeakSpectral
open Classical Finset Real
noncomputable section

variable {V : Type} [Fintype V]

theorem dyadic_rectangle {A : V → V → ℝ} {α : ℝ}
    (hα : 0 ≤ α) (h : RectangleBound A α) (S T : Finset V)
    (x : V → ℝ) (i j : ℤ)
    (hi : ∀ v ∈ S, (2:ℝ)^i ≤ |x v| ∧ |x v| ≤ (2:ℝ)^(i+1))
    (hj : ∀ v ∈ T, (2:ℝ)^j ≤ |x v| ∧ |x v| ≤ (2:ℝ)^(j+1)) :
    |∑ u ∈ S, ∑ v ∈ T, x u*A u v*x v| ≤
      16*α*sqrt (∑ u ∈ S, (x u)^2)*sqrt (∑ v ∈ T, (x v)^2) := by
  have hmass (U : Finset V) (k : ℤ) (hk : ∀ v ∈ U, (2:ℝ)^k ≤ |x v|) :
      (2:ℝ)^k*sqrt U.card ≤ sqrt (∑ v ∈ U, (x v)^2) := by
    have hq : 0 ≤ ∑ v ∈ U, (x v)^2 := sum_nonneg fun _ _ => sq_nonneg _
    apply (le_sqrt (by positivity) hq).mpr
    rw [mul_pow,sq_sqrt (Nat.cast_nonneg _),← nsmul_eq_mul',← sum_const]
    refine sum_le_sum fun v hv => ?_
    simpa only [sq_abs] using pow_le_pow_left₀ (by positivity) (hk v hv) 2
  have hS := hmass S i (fun v hv => (hi v hv).1)
  have hT := hmass T j (fun v hv => (hj v hv).1)
  have hbound := weighted_rectangle hα h S T x x
    (by positivity : 0 ≤ (2:ℝ)^(i+1)) (by positivity : 0 ≤ (2:ℝ)^(j+1))
    (fun v hv => (hi v hv).2) (fun v hv => (hj v hv).2)
  refine hbound.trans ?_
  simp only [sqrt_mul (Nat.cast_nonneg S.card),
    zpow_add₀ (by norm_num : (2:ℝ) ≠ 0),zpow_one]
  calc
    _ = (16*α)*((2:ℝ)^i*sqrt S.card)*((2:ℝ)^j*sqrt T.card) := by ring
    _ ≤ _ := mul_le_mul (mul_le_mul_of_nonneg_left hS (by positivity)) hT
      (by positivity) (by positivity)

def near (J : Finset ℤ) (R : ℕ) (i : ℤ) := J.filter fun j => |i-j| ≤ (R:ℤ)

theorem near_product_sum (J : Finset ℤ) (R : ℕ) (g : ℤ → ℝ) :
    (∑ i ∈ J, ∑ j ∈ near J R i, g i*g j) ≤ (2*(R:ℝ)+1)*∑ i ∈ J, (g i)^2 := by
  have hc (i : ℤ) : ((near J R i).card:ℝ) ≤ 2*(R:ℝ)+1 := by
    have hs : near J R i ⊆ Icc (i-(R:ℤ)) (i+R) := by
      intro j hj
      have ⟨hl,hh⟩ := abs_le.mp (mem_filter.mp hj).2
      exact mem_Icc.mpr ⟨by omega,by omega⟩
    refine (Nat.cast_le.mpr (card_le_card hs)).trans_eq ?_
    have hcard : (Icc (i-(R:ℤ)) (i+R)).card = 2*R+1 := by
      rw [Int.card_Icc]
      omega
    rw [hcard]
    push_cast
    rfl
  have hsym (i j : ℤ) : |i-j| ≤ (R:ℤ) ↔ |j-i| ≤ (R:ℤ) := by rw [abs_sub_comm]
  have he : (∑ i ∈ J, ∑ j ∈ near J R i, (g j)^2) =
      ∑ i ∈ J, ∑ _ ∈ near J R i, (g i)^2 := by
    simp only [near,sum_filter]
    rw [sum_comm]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    simp only [hsym j i]
  have hsum : (∑ i ∈ J, ∑ _ ∈ near J R i, (g i)^2) ≤
      (2*(R:ℝ)+1)*∑ i ∈ J, (g i)^2 := by
    simp only [sum_const,nsmul_eq_mul,mul_sum]
    exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hc i) (sq_nonneg _)
  calc
    _ ≤ ∑ i ∈ J, ∑ j ∈ near J R i, ((g i)^2+(g j)^2)/2 := by
      exact sum_le_sum fun i _ => sum_le_sum fun j _ => by nlinarith only [sq_nonneg (g i-g j)]
    _ = ∑ i ∈ J, ∑ _ ∈ near J R i, (g i)^2 := by
      calc
        _ = (∑ i ∈ J, ∑ j ∈ near J R i, ((g i)^2+(g j)^2))/2 := by
          simp only [sum_div]
        _ = _ := by simp only [sum_add_distrib,he]; ring
    _ ≤ _ := hsum

end
end Transition.WeakSpectral

#print axioms Transition.WeakSpectral.dyadic_rectangle
#print axioms Transition.WeakSpectral.near_product_sum
