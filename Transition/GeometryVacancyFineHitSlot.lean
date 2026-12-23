import Transition.GeometryVacancyFineHitSize
import Transition.GeometryVacancyRange
namespace Transition.Field.Fine.Hit
noncomputable section
open Real Finset Classical Filter Vacancy P8Hardcore
variable {n d : ℕ} {C : Type} [Fintype C]
variable {M A v δ : ℝ} {G : SimpleGraph (Fin n)} {H Y : Finset (Fin n)}

variable {w : Fin n → ℝ}

variable {a b x : ℝ}

theorem ref_bounds (r : Large d) (hx : 0 ≤ x) (ha : a ≤ 3*L d)
    (hl : a-2*err d ≤ d*x) (hu : d*x ≤ a+err d) :
    (1-2*err d)*exp (-a) ≤ (1-x)^d ∧ (1-x)^d ≤ (1+4*err d)*exp (-a) ∧
    x ≤ 1/2 := by
  have hd := r.hp
  have hs := pow_le_pow_right₀ r.hl (by decide : 2 ≤ 22)
  have hk := le_self_pow₀ r.hl (by decide : (2:ℕ) ≠ 0)
  have h := mul_le_mul_of_nonneg_left r.small.2 hd.le
  have hx' : x ≤ 1/2 := by
    apply le_of_mul_le_mul_left _ hd
    linarith only [hs,hk,r.budget,hu,ha,r.hL,h,r.small.2]
  have hq : d*x ≤ 4*L d := by linarith only [ha,hu,r.hL,r.small.2]
  have hq' : 2*d*x^2 ≤ err d := by
    apply le_of_mul_le_mul_left _ hd
    linarith only [pow_le_pow_left₀ (mul_nonneg hd.le hx) hq 2,hs,r.budget,
      mul_nonneg hd.le r.small.1.le]
  have hm := product_mean_bounds (d:=d) hx hx'
  refine ⟨?_,?_,hx'⟩
  · refine le_trans ?_ hm.1
    have hh := one_sub_le_exp_neg (2*err d)
    exact (mul_le_mul_of_nonneg_right hh (exp_nonneg (-a))).trans (by
      rw [← exp_add,exp_le_exp]; linarith)
  · refine hm.2.trans ?_
    have hh : exp (2*err d) ≤ 1+4*err d := by
      rw [← neg_neg (2*err d),exp_neg,inv_le_iff_one_le_mul₀ (exp_pos _)]
      have hh := one_sub_le_exp_neg (2*err d)
      linarith only [mul_le_mul_of_nonneg_left hh (by linarith [r.small.1] : 0 ≤ 1+4*err d),
        mul_le_mul_of_nonneg_right r.small.2 r.small.1.le,r.small.1]
    exact le_trans (by rw [← exp_add,exp_le_exp]; linarith)
      (mul_le_mul_of_nonneg_right hh (exp_nonneg (-a)))

theorem slot_estimate (r : Large d) (hn : 0 < n)
    (hG : ∀ i, (G.neighborSet i).ncard = d) (hc : CriticalCut 1000 (1/2) d G)
    (hs : (H.card:ℝ) ≤ 2*N n d*L d^4)
    (hw : ∀ i, 0 ≤ w i ∧ w i ≤ 0.514) (hsw : ∀ i ∉ H, w i = 0)
    (ha : Vacancy.mass d w ≤ 3*L d) :
    let x := slotMass G d H w
    Vacancy.mass d w-2*err d ≤ d*x ∧ (1-2*err d)*exp (-Vacancy.mass d w) ≤ (1-x)^d ∧
    (1-x)^d ≤ (1+4*err d)*exp (-Vacancy.mass d w) ∧ x ≤ 1/2 := by
  have hp : 0 < (n:ℝ) := by positivity
  obtain ⟨_,hh,hsmall⟩ := r.size hs
  have hh' : H.card < n := Nat.cast_lt (α:=ℝ) |>.mp (by linarith only [hh,hp])
  have hh'' : 2*H.card ≤ n := by exact_mod_cast (show 2*(H.card:ℝ) ≤ n by linarith only [hh,hp])
  have hx := (slot_ranges r.pos hG hh' hh'' H hw).1
  have hdx := mul_nonneg (Nat.cast_nonneg (α:=ℝ) d) hx
  obtain ⟨h₁,h₂⟩ := slot_bounds (G:=G) r.pos hh' hw hsw
  have h₃ : 1/(d:ℝ)^2 ≤ err d := by
    refine (one_div_le_one_div_of_le r.hp (le_self_pow₀ r.one (by decide : (2:ℕ) ≠ 0))).trans ?_
    rw [div_le_iff₀ r.hp]
    linarith only [r.budget,one_le_pow₀ r.hl (n:=22)]
  have h₄ : Vacancy.mass d w-2*err d ≤ d*slotMass G d H w := by
    apply le_of_mul_le_mul_left _ hp
    linarith only [h₁,r.internal hn hc hs,mul_le_mul_of_nonneg_left h₃ hp.le,
      mul_nonneg (Nat.cast_nonneg (α:=ℝ) H.card) hdx]
  refine ⟨h₄,ref_bounds r hx ha h₄ ?_⟩
  have h₅ : d*slotMass G d H w ≤ 4*L d := by
    apply le_of_mul_le_mul_left _ hp
    linarith only [h₂,mul_le_mul_of_nonneg_right hh hdx,mul_le_mul_of_nonneg_left ha hp.le,
      mul_nonneg hp.le (zero_le_one.trans r.hl)]
  apply le_of_mul_le_mul_left _ hp
  linarith only [h₂,hsmall,mul_le_mul_of_nonneg_left h₅ (Nat.cast_nonneg H.card)]

end
end Transition.Field.Fine.Hit
#print axioms Transition.Field.Fine.Hit.slot_estimate

