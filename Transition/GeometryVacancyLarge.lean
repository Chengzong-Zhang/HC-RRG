import Transition.GeometryVacancyHigh
import Transition.GeometryVacancyTiny

namespace Transition.Vacancy
noncomputable section
open P8Hardcore Real Finset Classical Filter
variable {n d : ℕ} {G : Graph n} {H Y : Finset (Fin n)} {w : Fin n → ℝ} {β : ℝ}

theorem size_small (r : Ready d β) {a : ℝ} (ha : 0 ≤ a) (ha' : a ≤ β) (hn : 0 < n)
    (hs : (H.card:ℝ) ≤ cap d a*n) : H.card < n ∧ 2*H.card ≤ n := by
  have h := hs.trans (mul_le_mul_of_nonneg_right
    ((r.cap_bound ha ha').2.1.trans r.negligible) (Nat.cast_nonneg _))
  have hp : (0:ℝ) < n := by positivity
  exact ⟨Nat.cast_lt (α:=ℝ) |>.mp (by linarith),
    by exact_mod_cast (show 2*(H.card:ℝ) ≤ n by linarith)⟩

def Admissible (d : ℕ) (β : ℝ) (G : Graph n) (H : Finset (Fin n)) (w : Fin n → ℝ) :=
  0 < n ∧ (∀ i, (G.neighborSet i).ncard = d) ∧ allEvents d β n G ∧
    CriticalCut 1000 (1/2) d G ∧ (H.card:ℝ) ≤ 10*N n d*L d ∧
    (∀ i, 0 ≤ w i ∧ w i ≤ 0.514) ∧ (∀ i ∉ H, w i = 0) ∧ 0.984*L d ≤ mass d w

theorem large_bounds (r : Ready d β) (h : Admissible d β G H w) :
    0.98*L d ≤ d*slotMass G d H w ∧
    (1-slotMass G d H w)^d ≤ (1+2*tiny d β)*exp (-mass d w) ∧
    (graphExcess G H w (trunc d β):ℝ) ≤ L d^2*N n d ∧
    total G H w (trunc d β) ≤ n*((1+2*tiny d β)*exp (-mass d w)+2*error d β) := by
  obtain ⟨hn,hG,he,hcut,hs,hw,hsw,hB⟩ := h
  have hcap : (H.card:ℝ) ≤ cap d 0*n := by rwa [r.cap_normal]
  obtain ⟨hH,hH'⟩ := size_small r le_rfl r.pos.le hn hcap
  obtain ⟨hx,hv,hv'⟩ := slot_ranges r.hd hG hH hH' ∅ hw
  have hl := mass_loss r.hd r.hL hcut hH hs hw hsw hx
  have hh : 0.98*L d ≤ d*slotMass G d H w := by
    linarith only [hl,hB,r.hL,r.loss,r.negligible]
  have hq : (1-slotMass G d H w)^d ≤ (1+2*tiny d β)*exp (-mass d w) := by
    refine (pow_le_pow_left₀ (hv.trans hv') (one_sub_le_exp_neg _) d).trans ?_
    rw [← exp_nat_mul]
    refine le_trans ?_ (mul_le_mul_of_nonneg_right
      (small_exp r.ht.le (by linarith [r.negligible])) (exp_nonneg _))
    rw [← exp_add,exp_le_exp]
    linarith only [hl,r.loss]
  refine ⟨hh,hq,high_count r.hd r.hL r.small hG he hcap hw hsw hh,?_⟩
  have hm := (monotone_sums r.hd hG hw (by unfold trunc power; positivity : 0 ≤ trunc d β) H ∅).1
  have ht := (abs_le.mp (high_total r.hd r.hL r.small he hcap hw hsw hh hG)).2
  have hp : 0 ≤ error d β := by unfold error power; positivity
  have ha := r.ht
  refine hm.trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_right
    (Nat.cast_le.mpr (Nat.sub_le n H.card)) (by positivity))
  linarith only [ht,mul_le_mul_of_nonneg_left hq (Nat.cast_nonneg (α:=ℝ) (n-H.card))]

theorem third_case (r : Ready d β) (h : Admissible d β G H w)
    (hb : (1+β/6)*L d ≤ mass d w) :
    (d:ℝ)/n*total G H w (trunc d β) ≤ 2*power d (-β/6) ∧
    (graphExcess G H w (trunc d β):ℝ) ≤ L d^2*N n d := by
  obtain ⟨_,_,hc,ht⟩ := large_bounds r h
  refine ⟨?_,hc⟩
  have hn : 0 < (n:ℝ) := Nat.cast_pos.mpr h.1
  have hp : 0 < power d (-1-β/6) := rpow_pos_of_pos r.hp _
  have hu : exp (-mass d w) ≤ power d (-1-β/6) := by
    rw [power,rpow_def_of_pos r.hp,exp_le_exp]
    unfold L at hb
    linarith only [hb]
  have he : error d β ≤ tiny d β * power d (-1-β/6) := by
    unfold error tiny power
    rw [← rpow_add r.hp]
    exact rpow_le_rpow_of_exponent_le r.one (by linarith [r.pos])
  have hh : (1+2*tiny d β)*exp (-mass d w)+2*error d β ≤ 2*power d (-1-β/6) := by
    have ha := r.ht
    linarith only [mul_le_mul_of_nonneg_left hu (by positivity : 0 ≤ 1+2*tiny d β),he,
      mul_le_mul_of_nonneg_right r.negligible hp.le,hp]
  refine (mul_le_mul_of_nonneg_left (ht.trans (mul_le_mul_of_nonneg_left hh hn.le))
    (by positivity : 0 ≤ (d:ℝ)/n)).trans_eq ?_
  rw [← mul_assoc,div_mul_cancel₀ _ hn.ne',mul_left_comm,power,power]
  nth_rw 1 [← rpow_one (d:ℝ)]
  rw [← rpow_add r.hp]
  ring_nf
end
end Transition.Vacancy
#print axioms Transition.Vacancy.third_case
