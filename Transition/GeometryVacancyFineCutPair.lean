import Transition.GeometryVacancyFineCutGrid
namespace Transition.Field.Fine.Cut
noncomputable section
open Real P8Hardcore Finset Classical Filter
variable {n d : ℕ} {G : Graph n} {S T : Finset (Fin n)}
variable {A B C M m τ η : ℝ} {x y w : Fin n → ℝ}


theorem pair (hd : 0 < d) (hn : 0 < n) (hL : 1 ≤ L d)
    (hg : Grid d d n G) (S T : Finset (Fin n)) :
    let q := (S.card:ℝ)*T.card/N n d
    let k := L d*((S.card:ℝ)+T.card)
    |cutCount G S T-q| ≤ 1001*(√q*√k+k) := by
  intro q k
  have hl := zero_le_one.trans hL
  have hq : 0 ≤ q := by unfold q N; positivity
  have hk : 0 ≤ k := by unfold k; positivity
  have h : q ≤ d*k := by
    have h₁ : (S.card:ℝ) ≤ n := Nat.cast_le.mpr ((card_le_univ S).trans_eq (Fintype.card_fin _))
    have h₂ : (T.card:ℝ) ≤ k := (le_add_of_nonneg_left (Nat.cast_nonneg (α:=ℝ) S.card)).trans
      (le_mul_of_one_le_left (by positivity) hL)
    unfold q N
    rw [div_div_eq_mul_div,div_le_iff₀ (by positivity : (0:ℝ)<n)]
    linarith only [mul_le_mul_of_nonneg_right (mul_le_mul h₁ h₂ (Nat.cast_nonneg _) (Nat.cast_nonneg _))
      (Nat.cast_nonneg (α:=ℝ) d)]
  obtain ⟨j,hj,h'⟩ := pick hd hq hk h
  have ht := hg j hj S T
  rw [inv_inv] at ht
  refine ht.trans (le_trans (le_of_eq ?_) h')
  unfold q k
  ring

def D (d n : ℕ) := 1001*√(L d)*√((N n d)⁻¹)
def E (d : ℕ) := 1001*L d

theorem pair_linear (hd : 0 < d) (hn : 0 < n) (hL : 1 ≤ L d)
    (hg : Grid d d n G) (S T : Finset (Fin n)) :
    |cutCount G S T-(S.card:ℝ)*T.card/N n d| ≤
      (D d n*√(T.card:ℝ)+E d)*S.card+(D d n*T.card)*√(S.card:ℝ)+E d*T.card := by
  refine (pair hd hn hL hg S T).trans ?_
  have hl := zero_le_one.trans hL
  rw [div_eq_mul_inv,sqrt_mul (by positivity : 0 ≤ (S.card:ℝ)*T.card),
    sqrt_mul (Nat.cast_nonneg _),sqrt_mul hl]
  have hh : √((S.card:ℝ)+T.card) ≤ √(S.card:ℝ)+√(T.card:ℝ) := by
    apply (Real.sqrt_le_iff).mpr
    refine ⟨by positivity,?_⟩
    rw [add_sq,sq_sqrt (Nat.cast_nonneg _),sq_sqrt (Nat.cast_nonneg _)]
    linarith only [mul_nonneg (sqrt_nonneg (S.card:ℝ)) (sqrt_nonneg (T.card:ℝ))]
  have h₁ := mul_le_mul_of_nonneg_left hh (by unfold D N; positivity :
    0 ≤ D d n*√(S.card:ℝ)*√(T.card:ℝ))
  rw [mul_add] at h₁
  have ht : √(T.card:ℝ)*√(T.card:ℝ) = T.card := Real.mul_self_sqrt (Nat.cast_nonneg _)
  have hs : √(S.card:ℝ)*√(S.card:ℝ) = S.card := Real.mul_self_sqrt (Nat.cast_nonneg _)
  unfold D E at *
  linarith only [h₁,congrArg (fun x => 1001*√(L d)*√((N n d)⁻¹)*√(S.card:ℝ)*x) ht,
    congrArg (fun x => 1001*√(L d)*√((N n d)⁻¹)*√(T.card:ℝ)*x) hs]

end
end Transition.Field.Fine.Cut
#print axioms Transition.Field.Fine.Cut.pair_linear

