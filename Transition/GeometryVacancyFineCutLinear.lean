import Transition.GeometryVacancyFineCutInduction
namespace Transition.Field.Fine.Cut
noncomputable section
open Real P8Hardcore Finset Classical Filter
variable {n d : ℕ} {G : Graph n} {S T : Finset (Fin n)}
variable {A B C M m τ η : ℝ} {x y w : Fin n → ℝ}


def vol (x : Fin n → ℝ) := ∑ i, x i
def quad (x : Fin n → ℝ) := ∑ i, (x i)^2
def offset (d : ℕ) (x : Fin n → ℝ) := √(quad x)+√(n:ℝ)*(1/(d:ℝ)^2)
def coefficient (d : ℕ) (x : Fin n → ℝ) := 5*√(L d)*offset d x

theorem potential_le (ht : 0 ≤ τ) (x : Fin n → ℝ) :
    potential τ x ≤ 2*(√(quad x)+√(n:ℝ)*τ)^2 := by
  have hx : 0 ≤ quad x := sum_nonneg fun _ _ => sq_nonneg _
  have h : potential τ x ≤ 2*quad x+n*τ^2 := by
    unfold potential quad
    rw [mul_sum,show (n:ℝ)*τ^2 = ∑ _ : Fin n, τ^2 by simp,← sum_add_distrib]
    exact sum_le_sum fun i _ => by nlinarith [sq_nonneg (x i-τ)]
  refine h.trans ?_
  rw [add_sq,mul_pow,sq_sqrt hx,sq_sqrt (Nat.cast_nonneg _)]
  linarith only [mul_nonneg (Nat.cast_nonneg (α:=ℝ) n) (sq_nonneg τ),
    mul_nonneg (sqrt_nonneg (quad x)) (mul_nonneg (sqrt_nonneg n) ht)]

theorem logarithm (hd : 0 < d) (hL : 1 ≤ L d) (hM : 0 ≤ M) (hM' : M ≤ 1) :
    log (M+1/(d:ℝ)^2)-log (1/(d:ℝ)^2) ≤ 3*L d := by
  have hd' : 1 ≤ (d:ℝ) := by exact_mod_cast hd
  have h₀ : 0 < M+1/(d:ℝ)^2 := by positivity
  have h₁ := log_le_sub_one_of_pos h₀
  have h₂ : 1/(d:ℝ)^2 ≤ 1 := (div_le_one (by positivity)).mpr (one_le_pow₀ hd')
  rw [show log (1/(d:ℝ)^2) = -((2:ℕ):ℝ)*log d by rw [one_div,log_inv,log_pow,neg_mul]]
  unfold L at *
  norm_num only [Nat.cast_ofNat]
  linarith only [h₁,h₂,hL,hM']

theorem linear_bound (hd : 0 < d) (hn : 0 < n) (hL : 1 ≤ L d) (hb : 0 ≤ B)
    (hw : ∀ S : Finset (Fin n), |∑ i ∈ S, w i| ≤ A*S.card+B*√(S.card:ℝ)+C)
    (hM : 0 ≤ M) (hM' : M ≤ 1) (hx : ∀ i, 0 ≤ x i ∧ x i ≤ M) :
    |∑ i, x i*w i| ≤ A*vol x+B*coefficient d x+C*M := by
  have h₀ : 0 < √(L d) := sqrt_pos.mpr (by linarith)
  have h₁ : 0 < offset d x := by unfold offset; positivity
  have h₂ := div_pos h₁ h₀
  have ht : 0 < 1/(d:ℝ)^2 := by positivity
  have h : Rule w x A B C M (1/(d:ℝ)^2) (offset d x/√(L d)) := linear ht h₂ hb hw hM hx
  refine le_trans h (add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ hb)) le_rfl)
  have hp : potential (1/(d:ℝ)^2) x ≤ 2*offset d x^2 := potential_le ht.le x
  refine le_trans (add_le_add (div_le_div_of_nonneg_right hp h₂.le)
    (mul_le_mul_of_nonneg_left (logarithm hd hL hM hM') h₂.le)) ?_
  unfold coefficient
  apply le_of_mul_le_mul_left _ h₀
  field_simp
  apply (div_le_iff₀ (mul_pos h₁ h₀)).mpr
  linarith only [congrArg (fun z => √(L d)*offset d x^2*z) (sq_sqrt (by linarith : 0 ≤ L d))]

end
end Transition.Field.Fine.Cut
#print axioms Transition.Field.Fine.Cut.linear_bound

