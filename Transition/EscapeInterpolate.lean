import Transition.EscapePoint
import Transition.EscapeGrid

namespace Transition.EscapeMarks
noncomputable section
open Real Finset Classical Vacancy
variable {n d : ℕ} (S B : Finset (Fin n)) (p : Pairing n d)

theorem birth_anti (D : Test d) {θ t : ℝ} (hθ : 0 ≤ θ) (ht : t ≤ 1) (h : θ ≤ t) :
    birth S B p D t ≤ birth S B p D θ := by
  apply sum_le_sum
  intro i _
  apply mul_le_mul_of_nonneg_right _ (le_max_right _ _)
  apply prod_le_prod
  · exact fun j _ => (loss_bounds (hθ.trans h) ht _).1
  · intro j _
    unfold loss
    split <;> linarith

theorem star_lip (r : BirthDegree d) (hn : 0 < n)
    (hS : (S.card:ℝ) ≤ 2*L d*N n d)
    (f : Fin n → Pigment d) (D : Test d) {θ t : ℝ} (h : θ ≤ t)
    (hh : (t-θ)*(2*L d) ≤ z d) :
    stars S f D θ - z d ≤ stars S f D t := by
  have hd := r.hd
  have hN : 0 < N n d := by unfold N; positivity
  have h₁ (u : Fin n) : loss θ (f u)*coeff D (f u)-loss t (f u)*coeff D (f u) ≤ t-θ := by
    rw [← sub_mul]
    obtain ⟨_,hs⟩ := coeff_bounds D (f u)
    have he : markFlag (· ≠ none) (f u) ≤ 1 := by unfold markFlag; split <;> norm_num
    unfold loss
    split
    · rw [show 1-θ-(1-t) = t-θ by ring]
      exact mul_le_of_le_one_right (sub_nonneg.mpr h) (hs.trans he)
    · simp [h]
  have h₂ := sum_le_sum (s:=S) (fun i _ => h₁ i)
  rw [sum_sub_distrib,sum_const,nsmul_eq_mul] at h₂
  have h₃ : (S.card:ℝ)*(t-θ) ≤ z d*N n d := by
    refine (mul_le_mul_of_nonneg_right hS (sub_nonneg.mpr h)).trans ?_
    linarith only [mul_le_mul_of_nonneg_right hh hN.le]
  unfold stars
  rw [sub_right_comm,sub_le_sub_iff_right,sub_le_comm,← sub_div,div_le_iff₀ hN]
  exact h₂.trans h₃

theorem grid_compare {θ t x T V : ℝ} (r : BirthDegree d) (h : θ ≤ t)
    (hh : (t-θ)*(2*L d) ≤ z d) (hx : x ≤ 2*L d)
    (hT : T ≤ 3*L d) (hpos : 0 < T-eps d) (hV : T-z d ≤ V) :
    exp (-θ*x)*(T-eps d) ≤ exp (-t*x)*(V-20*L d*z d) := by
  have hl : 1 ≤ L d := by linarith [r.hL]
  have hz : 0 ≤ z d := exp_nonneg _
  have h₁ : z d ≤ L d*z d := by simpa using mul_le_mul_of_nonneg_right hl hz
  have h₂ : 0 ≤ T-z d-20*L d*z d := by linarith only [hpos,h₁,r.gain,hz]
  have h₃ : 1-z d ≤ exp (-(t-θ)*x) := by
    linarith only [mul_le_mul_of_nonneg_left hx (sub_nonneg.mpr h),hh,add_one_le_exp (-(t-θ)*x)]
  have h₄ : T-eps d ≤ (1-z d)*(T-z d-20*L d*z d) := by
    linarith only [h₁,r.gain,hz,mul_le_mul_of_nonneg_left hT hz,sq_nonneg (z d),
      mul_nonneg (by linarith : 0 ≤ L d) (sq_nonneg (z d))]
  have h₅ := h₄.trans (mul_le_mul h₃ (sub_le_sub hV le_rfl) h₂ (exp_nonneg _))
  refine (mul_le_mul_of_nonneg_left h₅ (exp_nonneg _)).trans_eq ?_
  rw [← mul_assoc,← exp_add,show -θ*x+ -(t-θ)*x = -t*x by ring]

theorem interpolate (r : BirthDegree d) (hn : 0 < n)
    (hS : (S.card:ℝ) ≤ 2*L d*N n d) (D : Test d)
    (hg : ∀ t ∈ grid d, ¬pointFail S B D t p)
    {θ : ℝ} (hθ : 0 ≤ θ) (hu : θ ≤ 21/41) :
    target S B p D θ (eps d) ≤ birth S B p D θ := by
  have hd := r.hd
  have hN : 0 < N n d := by unfold N; positivity
  obtain ⟨t,ht,h,hz⟩ := grid_cover r hθ hu
  have ht' : t ≤ 1 := by linarith [(grid_bounds r ht).2]
  by_cases hpos : 0 < stars S (pigment B p) D θ-eps d
  swap
  · exact (mul_nonpos_of_nonneg_of_nonpos (by positivity) (le_of_not_gt hpos)).trans
      (birth_nonneg S B p D hθ (h.trans ht'))
  refine le_trans ?_ ((le_of_not_gt (hg t ht)).trans (birth_anti S B p D hθ ht' h))
  have hx : (remaining S B p).card/N n d ≤ 2*L d :=
    (div_le_iff₀ hN).mpr ((Nat.cast_le.mpr (card_filter_le _ _)).trans hS)
  have hc := grid_compare r h hz hx (star_bounds S hn hd (by linarith [r.hL])
    hS D (pigment B p) hθ (h.trans ht')) hpos (star_lip S r hn hS _ D h hz)
  unfold target
  rw [mul_assoc ((n:ℝ)*_),mul_assoc ((n:ℝ)*_)]
  exact mul_le_mul_of_nonneg_left hc (by positivity)

end
end Transition.EscapeMarks
#print axioms Transition.EscapeMarks.interpolate
