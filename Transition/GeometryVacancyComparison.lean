import Transition.GeometryVacancyLow
import Transition.GeometryVacancyTests
import Transition.GeometryVacancyNumeric

namespace Transition.Vacancy
noncomputable section
open P8Hardcore Real Finset Classical Filter
variable {n d : ℕ} {G : Graph n} {H Y : Finset (Fin n)} {w : Fin n → ℝ} {β : ℝ}

theorem sums_transfer (r : Ready d β) (hG : ∀ i, (G.neighborSet i).ncard = d)
    (hw : ∀ i, 0 ≤ w i ∧ w i ≤ 0.514) {M : ℝ} (hM : 0 ≤ M)
    (H Y : Finset (Fin n)) :
    total G H w M ≤ total G H (rounded d ∘ w) M ∧
    total G H (rounded d ∘ w) M ≤ (1+2*tiny d β)*total G H w M ∧
    tested G H Y (rounded d ∘ w) M ≤ (1+2*tiny d β)*tested G H Y w M ∧
    0 ≤ total G H w M ∧ 0 ≤ tested G H Y w M := by
  have hv (i : Fin n) : 0 ≤ min (vertexVacancy G w i) M :=
    le_min (prod_nonneg (fun j _ => sub_nonneg.mpr ((hw j).2.trans (by norm_num)))) hM
  have ht : 0 ≤ total G H w M := sum_nonneg (fun i _ => hv i.val)
  have hs : 0 ≤ tested G H Y w M := by
    unfold tested
    apply sum_nonneg
    intro i _
    split
    · exact hv i.val
    · exact le_rfl
  obtain ⟨h₁,h₂,h₃,_⟩ := monotone_sums r.hd hG hw hM H Y
  have he := (exp_le_exp.mpr r.small_round).trans
    (small_exp r.ht.le (by linarith [r.negligible]))
  rw [mul_comm] at h₂ h₃
  exact ⟨h₁,h₂.trans (mul_le_mul_of_nonneg_right he ht),
    h₃.trans (mul_le_mul_of_nonneg_right he hs),ht,hs⟩

def expected (G : Graph n) (d : ℕ) (H : Finset (Fin n)) (w : Fin n → ℝ) :=
  ((n-H.card:ℕ):ℝ)*(1-slotMass G d H w)^d

theorem expected_lower (r : Ready d β) {a : ℝ} (ha : 0 ≤ a) (ha' : a ≤ β)
    (hn : 0 < n) (hs : (H.card:ℝ) ≤ cap d a*n) (hw : ∀ i, 0 ≤ w i ∧ w i ≤ 0.514)
    (hsw : ∀ i ∉ H, w i = 0) (hB : mass d w ≤ 1.1*L d) (hx : 0 ≤ slotMass G d H w) :
    (1-3*tiny d β)*(n*exp (-mass d w)) ≤ expected G d H w := by
  have hh := slot_lower r ha ha' hn hs hw hsw hB hx
  have hcap := hs.trans (mul_le_mul_of_nonneg_right
    (r.cap_bound ha ha').2.1 (Nat.cast_nonneg _))
  have hH := (size_small r ha ha' hn hs).1
  unfold expected
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg _))
  rw [Nat.cast_sub hH.le,← mul_assoc,← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (exp_nonneg _)
  linarith only [hcap,mul_nonneg (Nat.cast_nonneg (α:=ℝ) H.card) r.ht.le]

theorem medium_error (r : Ready d β) (hu : mass d w ≤ (1+β/4)*L d) (H : Finset (Fin n)) :
    ((n-H.card:ℕ):ℝ)*(2*error d β) ≤ 2*tiny d β*(n*exp (-mass d w)) := by
  have hh : power d (-1-β/4) ≤ exp (-mass d w) := by
    rw [power,rpow_def_of_pos r.hp,exp_le_exp]
    unfold L at hu
    linarith only [hu]
  have h : error d β ≤ tiny d β * exp (-mass d w) :=
    r.upper_power.trans (mul_le_mul_of_nonneg_left hh r.ht.le)
  have ht := r.ht
  refine (mul_le_mul (Nat.cast_le.mpr (Nat.sub_le n H.card))
    (mul_le_mul_of_nonneg_left h (by norm_num : (0:ℝ) ≤ 2))
    (by unfold error power; positivity) (Nat.cast_nonneg _)).trans_eq ?_
  ring

theorem medium_total (r : Ready d β) (h : Admissible d β G H w)
    (hu : mass d w ≤ (1+β/4)*L d) :
    let m := n*exp (-mass d w)
    let u := total G H w (trunc d β)
    (1-3*tiny d β)*m ≤ expected G d H w ∧
      (1-7*tiny d β)*m ≤ u ∧ u ≤ (1+4*tiny d β)*m := by
  intro m u
  obtain ⟨hx,hq,_,_⟩ := large_bounds r h
  obtain ⟨hn,hG,he,hcut,hs,hw,hsw,hB⟩ := h
  have hcap : (H.card:ℝ) ≤ cap d 0*n := by rwa [r.cap_normal]
  have hl : mass d w ≤ 1.1*L d := hu.trans
    (mul_le_mul_of_nonneg_right (by linarith [r.small]) (by linarith [r.hL]))
  obtain ⟨hH,hH'⟩ := size_small r le_rfl r.pos.le hn hcap
  have h₀ := (slot_ranges r.hd hG hH hH' ∅ hw).1
  have hm : 0 < m := by unfold m; positivity
  have ht := r.ht
  have h₁ := expected_lower r le_rfl r.pos.le hn hcap hw hsw hl h₀
  have h₂ : expected G d H w ≤ (1+2*tiny d β)*m := by
    refine (mul_le_mul_of_nonneg_left hq (Nat.cast_nonneg (α:=ℝ) (n-H.card))).trans ?_
    refine (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.sub_le n H.card))
      (by positivity)).trans_eq ?_
    unfold m
    ring
  have ha := sums_transfer r hG hw (by unfold trunc power; positivity : 0 ≤ trunc d β) H ∅
  exact ⟨h₁,total_arithmetic hm ht.le r.negligible h₁ h₂
    ((high_total r.hd r.hL r.small he hcap hw hsw hx hG).trans
      (medium_error r hu H)) ha.1 ha.2.1⟩

end
end Transition.Vacancy
#print axioms Transition.Vacancy.medium_total
