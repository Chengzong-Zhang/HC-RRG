import Transition.ExitPath
namespace Transition.ExitPath
open P8Hardcore Finset
noncomputable section
open Classical
variable {A : Type*} [Fintype A] {P : A → A → ℝ} {μ : A → ℝ}

theorem given_law (hμ : IsProbability μ) {E : A → Prop} (he : 0 < mass μ E) :
    IsProbability (given μ E) := by
  constructor
  · intro x
    unfold given
    split
    · exact div_nonneg (hμ.1 _) he.le
    · exact le_rfl
  · have h (x : A) : given μ E x = (if E x then μ x else 0)/mass μ E := by
      by_cases h : E x <;> simp [given,h]
    simp only [h,← sum_div]
    exact div_self he.ne'

theorem given_pos {E : A → Prop} {x : A} (h : 0 < given μ E x) : E x := by
  by_contra hn
  simp [given,hn] at h

def stopped (P : A → A → ℝ) (E : A → Prop) (n : ℕ) (x : A) :=
  if E x then leave P E n x else 0

theorem stopped_pos (hp : IsKernel P) (E : A → Prop) (n : ℕ) (x : A) :
    0 ≤ stopped P E n x := by
  unfold stopped
  split
  · exact (leave_bounds hp E n x).1
  · exact le_rfl

def Boundary (P : A → A → ℝ) (E D : A → Prop) :=
  ∀ x y, E x → ¬ E y → 0 < P x y → D x

theorem stopped_succ (hp : IsKernel P) {E D : A → Prop} (hd : Boundary P E D)
    (n : ℕ) (x : A) :
    stopped P E (n+1) x ≤ (if D x then 1 else 0) + step P (stopped P E n) x := by
  have hn : 0 ≤ step P (stopped P E n) x := sum_nonneg fun y _ =>
    mul_nonneg (hp.1 x y) (stopped_pos hp E n y)
  by_cases hx : E x
  · rw [stopped,if_pos hx]
    by_cases h : D x
    · rw [if_pos h]
      exact (leave_bounds hp E (n+1) x).2.trans (le_add_of_nonneg_right hn)
    rw [if_neg h,zero_add,leave_succ E n hx]
    refine le_of_eq (sum_congr rfl fun y _ => ?_)
    rcases (hp.1 x y).eq_or_lt with he|he
    · rw [← he,zero_mul,zero_mul]
    · have hy : E y := by_contra fun h' => h (hd x y hx h' he)
      rw [stopped,if_pos hy]
  · rw [stopped,if_neg hx]
    exact add_nonneg (by split <;> norm_num) hn

theorem stationary_union (hp : IsKernel P) (hμ : IsProbability μ) (hs : evolve P μ = μ)
    {E D : A → Prop} (hd : Boundary P E D) (n : ℕ) :
    mean μ (stopped P E n) ≤ n * mass μ D := by
  induction n with
  | zero =>
    have h (x : A) : stopped P E 0 x = 0 := by
      by_cases hx : E x <;> simp [stopped,leave,pay,hx]
    simp [mean,h]
  | succ n ih =>
    have h := sum_le_sum (s:=univ) fun x _ =>
      mul_le_mul_of_nonneg_left (stopped_succ hp hd n x) (hμ.1 x)
    simp only [mul_add,mul_ite,mul_one,mul_zero,sum_add_distrib] at h
    have he : mean μ (step P (stopped P E n)) = mean μ (stopped P E n) :=
      (mean_evolve _ _ _).symm.trans (by rw [hs])
    change mean μ (stopped P E (n+1)) ≤ mass μ D + mean μ (step P (stopped P E n)) at h
    rw [he] at h
    rw [Nat.cast_succ]
    linarith

/-- The conditioning event may be a subset of the safe event (e.g. prescribed distant bits). -/
theorem conditioned_union (hp : IsKernel P) (hμ : IsProbability μ) (hs : evolve P μ = μ)
    {E D C : A → Prop} (hd : Boundary P E D) (hc : ∀ x, C x → E x)
    (hm : 0 < mass μ C) (n : ℕ) :
    mean (given μ C) (leave P E n) ≤ n * mass μ D / mass μ C := by
  rw [le_div_iff₀ hm,mean,sum_mul]
  refine le_trans ?_ (stationary_union hp hμ hs hd n)
  refine sum_le_sum fun x _ => ?_
  by_cases h : C x
  · rw [given,if_pos h,stopped,if_pos (hc x h)]
    field_simp
    <;> exact le_rfl
  · rw [given,if_neg h,zero_mul,zero_mul]
    exact mul_nonneg (hμ.1 _) (stopped_pos hp E n x)
end
end Transition.ExitPath
