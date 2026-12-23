import Transition.SmallActivityInclusion
import Transition.SmallActivityBounded
import Mathlib.Algebra.GeomSum
namespace Transition.Local
open P8Hardcore Finset
noncomputable section
open Classical
set_option maxHeartbeats 650000
variable {n d k : ℕ} {q β : ℝ}

theorem component_geometric (hd : 1 ≤ d) (hq : 0 < q) (hb : 0 ≤ β)
    (hb' : β ≤ q^2/(4*(d:ℝ)^2)) (t : ℕ) :
    ((d:ℝ)^(2*(t-1))) * (β^t * componentCost q t) ≤ 4 * (1/2:ℝ)^t := by
  have hd' : (1:ℝ) ≤ d := by exact_mod_cast hd
  have hi : (0:ℝ) < d := by linarith
  have ht : (t:ℝ) ≤ (2:ℝ)^t := by
    exact_mod_cast (Nat.lt_two_pow_self (n:=t)).le
  have he : (d:ℝ)^(2*(t-1)) ≤ (d:ℝ)^(2*t) :=
    pow_le_pow_right₀ hd' (by omega)
  unfold componentCost
  calc
    _ ≤ (d:ℝ)^(2*t) * ((q^2/(4*(d:ℝ)^2))^t * (4*2^t/(q^t)^2)) := by gcongr
    _ = _ := by
      rw [pow_mul,div_pow,mul_pow,← pow_mul,← pow_mul,← pow_mul]
      have hf : (4:ℝ)^t = (2:ℝ)^t * 2^t := by rw [← mul_pow]; norm_num
      rw [hf,div_pow,one_pow,show t*2 = 2*t by omega]
      field_simp <;> ring

theorem layer_geometric (m : ℕ) :
    (∑ t ∈ range m, 4*(1/2:ℝ)^t) ≤ 8 := by
  rw [← mul_sum]
  have h := geom_sum_mul (1/2:ℝ) m
  linarith only [h,pow_nonneg (by norm_num : (0:ℝ) ≤ 1/2) m]

theorem count_payment (hk : k ≤ n) (hb : 0 ≤ β) (hb' : β ≤ 1)
    (h : (k:ℝ) ≤ β*n) {A : Finset (Fin n)} {t : ℕ} (ha : A.card = t) (hq : 0 < q) :
    (∑ B ∈ layer n k, if A ⊆ B then componentCost q t else 0) ≤
      (layer n k).card * (β^t * componentCost q t) := by
  have hp := inclusion_bound A hk hb hb' h
  rw [ha] at hp
  rw [← sum_filter,sum_const,nsmul_eq_mul,← mul_assoc,mul_comm ((layer n k).card:ℝ)]
  exact mul_le_mul_of_nonneg_right hp (by unfold componentCost; positivity)
end
end Transition.Local
#print axioms Transition.Local.component_geometric
