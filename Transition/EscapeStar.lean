import Transition.EscapeColors
import Transition.PoolSize

namespace Transition.EscapeMarks
noncomputable section
open Real Finset Classical Vacancy
variable {n d : ℕ} (S B : Finset (Fin n)) (p : Pairing n d)

theorem star_bounds (hn : 0 < n) (hd : 0 < d) (hL : 1 ≤ L d)
    (hS : (S.card:ℝ) ≤ 2*L d*N n d) (D : Test d) (f : Fin n → Pigment d)
    {θ : ℝ} (hθ : 0 ≤ θ) (hθ' : θ ≤ 1) :
    stars S f D θ ≤ 3*L d := by
  have hN : 0 < N n d := by unfold N; positivity
  have hh : (∑ u ∈ S, loss θ (f u)*coeff D (f u))/N n d ≤ 2*L d := by
    apply (div_le_iff₀ hN).mpr
    refine le_trans (sum_le_sum fun u _ => (weighted_coeff hθ hθ' D (f u)).2) ?_
    simpa using hS
  unfold stars
  linarith only [hL,hh,(cut_bounds D).1]

theorem spent (u : Fin n) (D : Test d) {θ : ℝ} (hθ : 0 ≤ θ) (hθ' : θ ≤ 1)
    (hL : 1 ≤ L d) :
    hitsB B p u * (loss θ (pigment B p u)*coeff D (pigment B p u)) ≤ L d := by
  have hl : 0 ≤ L d := by linarith
  by_cases hk : hitsB B p u < K d
  · refine (mul_le_of_le_one_right (Nat.cast_nonneg _)
      (weighted_coeff hθ hθ' D (pigment B p u)).2).trans ?_
    have h := (Nat.cast_le (α:=ℝ)).mpr hk.le
    exact h.trans ((Nat.floor_le (by positivity : 0 ≤ 0.001*L d)).trans (by linarith))
  · simp [pigment,coeff,hk,hl]

theorem star_slots [Nonempty (remainingPool S B true p)]
    (hSB : Disjoint S B) (hn : 0 < n) (hd : 0 < d)
    (hL : 1 ≤ L d) (hS : (S.card:ℝ) ≤ 2*L d*N n d)
    (D : Test d) {θ : ℝ} (hθ : 0 ≤ θ) (hθ' : θ ≤ 1)
    (e : remainingSource S B true p ↪ remainingPool S B true p) :
    stars S (pigment B p) D θ - 2*(L d)^2/d ≤
      (d:ℝ)*expectation (exposedLaw S B p (pigment B p) none e)
        (fun c => loss θ c*coeff D c) - cut D := by
  let w := exposedLaw S B p (pigment B p) none e
  let r := fun c => loss θ c*coeff D c
  let E := expectation w r
  let A := ∑ u ∈ S, r (pigment B p u)
  have hp := exposedLaw_prob S B p (pigment B p) none e
  have hE : 0 ≤ E := sum_nonneg fun c _ => mul_nonneg (hp.1 c) (weighted_coeff hθ hθ' D c).1
  have hM : (Fintype.card (remainingPool S B true p):ℝ) ≤ (n:ℝ)*d := by
    exact_mod_cast (remainingPool_card_bounds S B true p hSB).2
  have he : (d:ℝ)*A-S.card*L d ≤ n*d*E := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_right hM hE)
    unfold E w
    rw [exposedLaw_sum S B p hSB _ _ r (by simp [r,coeff])]
    unfold A
    rw [mul_sum,← nsmul_eq_mul,← sum_const,← sum_sub_distrib]
    exact sum_le_sum fun u _ => by
      rw [sub_mul]
      exact sub_le_sub_left (spent B p u D hθ hθ' hL) _
  have hx := mul_le_mul_of_nonneg_right hS (by linarith : 0 ≤ L d)
  have hn' : 0 < (n:ℝ) := by positivity
  change A/N n d - cut D - 2*(L d)^2/d ≤ d*E - cut D
  apply le_of_mul_le_mul_left _ hn'
  rw [mul_sub,mul_sub,mul_sub,show (n:ℝ)*(A/N n d) = d*A by unfold N; field_simp; ring]
  rw [show 2 * L d * N n d * L d = (n:ℝ)*(2*L d^2/d) by unfold N; ring] at hx
  linarith only [he,hx]

theorem star_mean [Nonempty (remainingPool S B true p)]
    (hSB : Disjoint S B) (hn : 0 < n) (hd : 0 < d)
    (hL : 1 ≤ L d) (hS : (S.card:ℝ) ≤ 2*L d*N n d)
    (D : Test d) {θ : ℝ} (hθ : 0 ≤ θ) (hθ' : θ ≤ 1)
    (e : remainingSource S B true p ↪ remainingPool S B true p) :
    (1-θ*exposedLaw S B p (pigment B p) none e (some 0))^d *
      (stars S (pigment B p) D θ - 2*(L d)^2/d) ≤
      expectation (C:=Fin d → Pigment d)
        (colorWeight (exposedLaw S B p (pigment B p) none e))
        (score (loss θ) (coeff D) (cut D)) := by
  have hp := exposedLaw_prob S B p (pigment B p) none e
  have ha := loss_bounds (d:=d) hθ hθ'
  rw [← loss_mean _ hp θ]
  refine le_trans ?_ (score_lower _ (loss θ) _ _ hp
    (fun c => (ha c).1) (fun c => (ha c).2) (fun c => (coeff_bounds D c).1))
  exact mul_le_mul_of_nonneg_left (star_slots S B p hSB hn hd hL hS D hθ hθ' e)
    (pow_nonneg (sum_nonneg fun i _ => mul_nonneg (hp.1 _) (ha i).1) _)

end
end Transition.EscapeMarks
#print axioms Transition.EscapeMarks.star_mean
