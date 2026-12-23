import Transition.RateRAnalysis
import Transition.RateRMass

namespace Transition.Vacancy
noncomputable section
open P8Hardcore Real Finset Classical Filter
variable {n d : ℕ} {G : Graph n} {H : Finset (Fin n)} {w : Fin n → ℝ}

theorem r_ref_estimate (r : RReady d) (hn : 0 < n)
    (hG : ∀ i, (G.neighborSet i).ncard = d) (hc : CriticalCut 1000 (1/2) d G)
    (hs : (H.card:ℝ) ≤ 5*N n d*L d^11)
    (hw : ∀ i, 0 ≤ w i ∧ w i ≤ 1) (hsw : ∀ i ∉ H, w i = 0)
    (ha : mass d w ≤ 3*L d) :
    0.9*exp (-mass d w) ≤ (1-slotMass G d H w)^d ∧
    (1-slotMass G d H w)^d ≤ 1.1*exp (-mass d w) := by
  have hp : 0 < (n:ℝ) := by positivity
  have hx := r_slot_nonneg r.pos hG H hw
  have hdx := mul_nonneg (Nat.cast_nonneg (α:=ℝ) d) hx
  obtain ⟨_,hh,hsmall⟩ := r_size r hs
  have hh' : H.card < n := Nat.cast_lt (α:=ℝ) |>.mp (by linarith only [hh,hp])
  obtain ⟨h₁,h₂⟩ := r_slot_bounds (G:=G) r.pos hh' hw hsw
  apply r_reference r hx ha
  · apply le_of_mul_le_mul_left _ hp
    linarith only [h₁,r_internal_cut r hn hc hs,mul_le_mul_of_nonneg_left
      (r_error_dom r).2 hp.le,mul_nonneg (Nat.cast_nonneg (α:=ℝ) H.card) hdx]
  · have h₃ : d*slotMass G d H w ≤ 4*L d := by
      apply le_of_mul_le_mul_left _ hp
      linarith only [h₂,mul_le_mul_of_nonneg_right hh hdx,mul_le_mul_of_nonneg_left ha hp.le,
        mul_nonneg hp.le (zero_le_one.trans r.log)]
    apply le_of_mul_le_mul_left _ hp
    linarith only [h₂,hsmall,mul_le_mul_of_nonneg_left h₃ (Nat.cast_nonneg H.card)]

theorem r_grid_estimate (r : RReady d) (hg : rGrid d n G)
    (hs : (H.card:ℝ) ≤ 5*N n d*L d^11)
    (hw : ∀ i, 0 ≤ w i ∧ w i ≤ 1) (hsw : ∀ i ∉ H, w i = 0) :
    |(∑ i : Outside H, vertexVacancy G (rounded d ∘ w) i.val)-
      Fintype.card (Outside H)*(1-slotMass G d H w)^d| ≤
      Fintype.card (Outside H)*(((1-slotMass G d H w)^d+rError d)/10) := by
  have h := hg H (r_size r hs).1 (paint d H ∅ w) (paint_blank H ∅ w)
  have he := r_paint r.pos H w hw hsw
  have hh := congrFun he
  simp only [Function.comp_apply] at hh
  have hq : graphMoment G d H (paint d H ∅ w) none (fun c => 1-rWeight d c) =
      1-slotMass G d H w := by
    simp only [graphMoment,show rWeight d none = 0 by rfl,sub_zero,slotMass,graphSlot,id_eq,
      Function.comp_apply,hh,sub_right_comm (1:ℝ) _ 1,sub_self,zero_sub,mul_neg,
      sum_neg_distrib,neg_div]
    <;> ring
  dsimp only [shiftedControl] at h
  rw [hq,he] at h
  exact h

theorem r_error_small (r : RReady d) {a : ℝ} (ha : a ≤ L d-17*Real.log (L d)) :
    rError d ≤ 0.1*exp (-a) := by
  have hd : 0 < (d:ℝ) := by exact_mod_cast r.pos
  have hl : 0 < L d := by linarith [r.hl]
  have h : exp (17*Real.log (L d)-L d) ≤ exp (-a) := exp_le_exp.mpr (by linarith)
  rw [exp_sub,show (17:ℝ) = ↑(17:ℕ) by norm_num,exp_nat_mul,exp_log hl,
    show exp (L d) = d from exp_log hd] at h
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h (by norm_num : (0:ℝ) ≤ 0.1))
  unfold rError
  rw [← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ hd.le
  linarith only [pow_le_pow_right₀ r.log (by decide : 16 ≤ 17),
    mul_le_mul_of_nonneg_right r.hl (pow_nonneg hl.le 15),pow_nonneg hl.le 15]

theorem r_estimate (r : RReady d) (hn : 0 < n) (hG : ∀ i, (G.neighborSet i).ncard = d)
    (hc : CriticalCut 1000 (1/2) d G) (hg : rGrid d n G)
    (hs : (H.card:ℝ) ≤ 5*N n d*L d^11)
    (hw : ∀ i, 0 ≤ w i ∧ w i ≤ 1) (hsw : ∀ i ∉ H, w i = 0)
    (ha : mass d w ≤ 3*L d) :
    let a := mass d w
    let R := (∑ i : Outside H, vertexVacancy G w i.val)/n
    R ≤ 2*exp (-a)+rError d ∧
      (a ≤ L d-17*Real.log (L d) → (1/2)*exp (-a) ≤ R) := by
  intro a R
  have hp : 0 < (n:ℝ) := by positivity
  obtain ⟨hu,hv⟩ := r_ref_estimate r hn hG hc hs hw hsw ha
  obtain ⟨hb,ht⟩ := abs_le.mp (r_grid_estimate r hg hs hw hsw)
  obtain ⟨h₁,h₂⟩ := r_round_sum r.pos hG H hw
  have hh := (r_size r hs).2.1
  have hh' : H.card < n := Nat.cast_lt (α:=ℝ) |>.mp (by linarith only [hh,hp])
  have he : (Fintype.card (Outside H):ℝ) = n-H.card := by
    unfold Outside
    rw [Fintype.card_subtype_compl (· ∈ H),Fintype.card_coe,Fintype.card_fin,Nat.cast_sub hh'.le]
  let m := (Fintype.card (Outside H):ℝ)
  have hm : 0 ≤ m := Nat.cast_nonneg _
  have hmn : m ≤ (n:ℝ) := he.le.trans (sub_le_self _ (Nat.cast_nonneg _))
  have hnm : 0.99*(n:ℝ) ≤ m := by unfold m; linarith only [he,hh]
  have he' : 0 ≤ rError d := (r_rates r).2.2.1.le
  unfold R a
  constructor
  · apply (div_le_iff₀ hp).mpr
    linarith only [ht,h₁,mul_le_mul_of_nonneg_left hv hm,
      mul_le_mul_of_nonneg_right hmn (exp_nonneg (-mass d w)),
      mul_le_mul_of_nonneg_right hmn he',mul_nonneg hp.le he',mul_nonneg hp.le (exp_nonneg (-mass d w))]
  · intro hl
    apply (le_div_iff₀ hp).mpr
    have hs' := r_error_small r hl
    linarith only [hb,h₂,mul_le_mul_of_nonneg_left hu hm,
      mul_le_mul_of_nonneg_left hs' hm,mul_le_mul_of_nonneg_left (r_error_dom r).1 hm,
      mul_le_mul_of_nonneg_right hnm (exp_nonneg (-mass d w)),
      mul_nonneg hp.le (exp_nonneg (-mass d w))]

end
end Transition.Vacancy
#print axioms Transition.Vacancy.r_estimate
