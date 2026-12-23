import Transition.RateAligned

namespace Transition.Band
noncomputable section
open Real Finset Classical
variable {d : ℕ} {l : ℝ}

/-- Occupancy of a root from the branch marginals seen when the root is empty. -/
def bp (l : ℝ) (t : Fin d → ℝ) :=
  let a := l*∏ j, (1-t j)
  a/(1+a)

def posterior (l : ℝ) (t : Fin d → ℝ) : Star d :=
  (bp l t,fun j => (1-bp l t)*t j)

theorem bp_bounds (hl : 0 < l) {t : Fin d → ℝ}
    (ht : ∀ j, 0 ≤ t j ∧ t j ≤ l/(1+l)) :
    l/(l+(1+l)^d) ≤ bp l t ∧ bp l t ≤ l/(1+l) := by
  let a := ∏ j, (1-t j)
  have hp : 0 < 1+l := by positivity
  have h₁ : 1/(1+l)^d ≤ a := by
    have h (j : Fin d) : 1/(1+l) ≤ 1-t j := by
      have ha : 1/(1+l)+l/(1+l) = 1 := by rw [← add_div,div_self hp.ne']
      linarith only [ha,(ht j).2]
    simpa only [prod_const,card_univ,Fintype.card_fin,div_pow,one_pow] using
      prod_le_prod (s:=univ) (fun _ _ => by positivity) (fun j _ => h j)
  have ha : 0 < a := lt_of_lt_of_le (by positivity) h₁
  have h₂ : a ≤ 1 := prod_le_one (fun j _ =>
    sub_nonneg.mpr ((ht j).2.trans ((div_le_one hp).mpr (by linarith))))
      (fun j _ => sub_le_self _ (ht j).1)
  change l/(l+(1+l)^d) ≤ (l*a)/(1+l*a) ∧ (l*a)/(1+l*a) ≤ l/(1+l)
  constructor
  · rw [div_le_div_iff₀ (by positivity) (by positivity)]
    linarith only [mul_le_mul_of_nonneg_left ((div_le_iff₀ (by positivity)).mp h₁) hl.le]
  · rw [div_le_div_iff₀ (by positivity) hp]
    linarith only [mul_le_mul_of_nonneg_left h₂ hl.le]

theorem posterior_aligned (hd : 0 < d) (hl : 0 < l) {t : Fin d → ℝ}
    (ht : ∀ j, l/(l+(1+l)^(d-1)) ≤ t j ∧ t j ≤ l/(1+l)) :
    Aligned l (posterior l t) := by
  have ht₀ (j : Fin d) : 0 ≤ t j := le_trans (by positivity) (ht j).1
  have ht₁ (j : Fin d) : t j < 1 := (ht j).2.trans_lt
    ((div_lt_one (by positivity)).mpr (by linarith))
  obtain ⟨hs,hs'⟩ := bp_bounds hl (fun j => ⟨ht₀ j,(ht j).2⟩)
  let a := ∏ j, (1-t j)
  have ha : 0 < a := prod_pos (fun j _ => sub_pos.mpr (ht₁ j))
  have he : 1-bp l t = 1/(1+l*a) := by
    change 1-l*a/(1+l*a) = _
    field_simp
    <;> ring
  refine ⟨hs,hs',?_,?_⟩
  · intro j
    change _ ≤ (1-bp l t)*t j ∧ (1-bp l t)*t j ≤ _*(1-bp l t)
    rw [he]
    constructor
    · have ha' : a ≤ 1-t j := by
        unfold a
        rw [← mul_prod_erase _ _ (mem_univ j)]
        exact mul_le_of_le_one_right (sub_nonneg.mpr (ht₁ j).le)
          (prod_le_one (fun k _ => sub_nonneg.mpr (ht₁ k).le)
            (fun k _ => sub_le_self _ (ht₀ k)))
      rw [div_mul_eq_mul_div,one_mul,div_le_div_iff₀ (by positivity) (by positivity)]
      have hh := (div_le_iff₀ (by positivity)).mp (ht j).1
      rw [show (1+l)^d = (1+l)^(d-1)*(1+l) by
        rw [← pow_succ,Nat.sub_add_cancel hd]]
      linarith only [mul_le_mul_of_nonneg_right hh (by positivity : 0 ≤ 1+l),
        mul_le_mul_of_nonneg_left ha' (sq_nonneg l)]
    · rw [mul_comm]
      exact mul_le_mul_of_nonneg_right (ht j).2 (by positivity)
  · change bp l t*(1-bp l t)^d = l*(1-bp l t)*∏ j, (1-bp l t-(1-bp l t)*t j)
    have hprod : (∏ j, (1-bp l t-(1-bp l t)*t j)) = (1-bp l t)^d*a := by
      simp_rw [show ∀ j, 1-bp l t-(1-bp l t)*t j = (1-bp l t)*(1-t j) by intro j; ring]
      rw [prod_mul_distrib,prod_const,card_univ,Fintype.card_fin]
      <;> rfl
    rw [hprod,he,show bp l t = l*a/(1+l*a) from rfl]
    ring

theorem aligned_branches (hd : 0 < d) (hl : 0 < l)
    (t : Fin d → Fin (d-1) → ℝ) (ht : ∀ j k, 0 ≤ t j k ∧ t j k ≤ l/(1+l)) :
    Aligned l (posterior l (fun j => bp l (t j))) :=
  posterior_aligned hd hl (fun j => bp_bounds hl (ht j))

end
end Transition.Band
#print axioms Transition.Band.aligned_branches
