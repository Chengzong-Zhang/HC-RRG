import Transition.RelaxedAnchorPerm
import Mathlib.Analysis.SpecialFunctions.Exp
namespace Transition.Relaxed
open Real Finset Equiv Equiv.Perm
noncomputable section
open Classical
variable {A : Type} [Fintype A] {S : Finset A} {z : A} {f : Perm A → ℝ} {K : ℝ}

def LipSwaps (K : ℝ) (f : Perm A → ℝ) : Prop :=
  ∀ (e : Perm A) (x y : A), |f (swap x y * e) - f e| ≤ K

theorem avg_diff (hz : z ∈ S) (a b : A → ℝ) (h : ∀ i ∈ S, |a i-b i| ≤ K) :
    |(∑ i ∈ S, a i)/S.card - (∑ i ∈ S, b i)/S.card| ≤ K := by
  have hc : 0 < (S.card:ℝ) := Nat.cast_pos.mpr (card_pos.mpr ⟨z,hz⟩)
  rw [← sub_div,← sum_sub_distrib,abs_div,abs_of_pos hc,div_le_iff₀ hc,mul_comm]
  exact (abs_sum_le_sum_abs _ _).trans ((sum_le_sum h).trans_eq (by rw [sum_const,nsmul_eq_mul]))

theorem avg_lip (hz : z ∈ S) (hf : LipSwaps K f) : LipSwaps K (avgSwap S z f) := by
  intro e x y
  apply avg_diff hz
  intro i _
  rw [mul_assoc]
  exact hf _ _ _

theorem avg_deviation (hz : z ∈ S) (hf : LipSwaps K f) (e : Perm A) (x : A) :
    |f (e*swap z x)-avgSwap S z f e| ≤ 2*K := by
  have hc : 0 < (S.card:ℝ) := Nat.cast_pos.mpr (card_pos.mpr ⟨z,hz⟩)
  have h (y : A) : |f (e*swap z y)-f e| ≤ K := by
    rw [mul_swap_eq_swap_mul]
    exact hf _ _ _
  have ha := avg_diff hz (fun _ => f (e*swap z x)) (fun y => f (e*swap z y))
    (K:=2*K) (fun i _ => by
      have h1 := abs_le.mp (h i)
      have h2 := abs_le.mp (h x)
      rw [abs_le]
      constructor <;> linarith)
  rwa [sum_const,nsmul_eq_mul,mul_div_cancel_left₀ _ hc.ne'] at ha

theorem avg_mgf (hz : z ∈ S) (hf : LipSwaps K f) (hk : 2*K ≤ 1) (e : Perm A) :
    avgSwap S z (fun q => exp (f q)) e ≤ exp ((2*K)^2) * exp (avgSwap S z f e) := by
  let μ := avgSwap S z f e
  let g := fun i => f (e * swap z i)
  have hc : 0 < (S.card:ℝ) := Nat.cast_pos.mpr (card_pos.mpr ⟨z,hz⟩)
  have ha : ∑ i ∈ S, g i = S.card * μ := by
    unfold μ avgSwap g
    rw [mul_div_cancel₀ _ hc.ne']
  have hi (i : A) (_ : i ∈ S) : exp (g i) ≤
      (exp ((2*K)^2) + (g i-μ))*exp μ := by
    have h : |g i-μ| ≤ 2*K := avg_deviation hz hf e i
    have hh := (abs_le.mp (Real.abs_exp_sub_one_sub_id_le (h.trans hk))).2
    have hs := pow_le_pow_left₀ (abs_nonneg _) h 2
    rw [sq_abs] at hs
    rw [show exp (g i)=exp (g i-μ)*exp μ by rw [← exp_add,sub_add_cancel]]
    apply mul_le_mul_of_nonneg_right _ (exp_nonneg _)
    linarith only [hh,hs,add_one_le_exp ((2*K)^2)]
  rw [avgSwap,div_le_iff₀ hc]
  refine (sum_le_sum hi).trans_eq ?_
  rw [← sum_mul,sum_add_distrib,sum_sub_distrib,sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul,
    ha,sub_self,add_zero]
  change _ = _ * exp μ * _
  ring

theorem step_mgf (hz : z ∈ S) (hf : LipSwaps K f) (hk : 2*K ≤ 1) :
    (∑ e, exp (f e)) ≤ exp ((2*K)^2) * ∑ e, exp (avgSwap S z f e) := by
  rw [← avgSwap_sum hz (fun q => exp (f q)),mul_sum]
  exact sum_le_sum fun e _ => avg_mgf hz hf hk e
end
end Transition.Relaxed
