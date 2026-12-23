import Transition.EscapeRow
import Transition.EscapeContradiction

namespace Transition.EscapeMarks
noncomputable section
open Classical Finset Real P8Hardcore
variable {d n : ℕ} {s β w : ℝ} (G : Graph n) (S B : Finset (Fin n))

theorem anchor_load (hn : 0 < n) (hd : 0 < d) (hk : 1 ≤ K d) :
    column (data G S B w d) 0 ≤ (S.card:ℝ)/N n d ∧
    tiltedColumn (data G S B w d) 1 ≤ covered (data G S B w d) := by
  have hN : 0 < N n d := by unfold N; positivity
  have h₁ := div_le_div_of_nonneg_right (Nat.cast_le.mpr
    (show (classSet G S B 0).card ≤ S.card from card_filter_le _ _)) hN.le
  have hu : Disjoint (classSet G S B 0) (classSet G S B 1) := by
    apply disjoint_left.mpr
    intro u hu hv
    exact Nat.zero_ne_one ((mem_filter.mp hu).2.symm.trans (mem_filter.mp hv).2)
  have hh := card_le_card (union_subset (filter_subset _ _) (filter_subset _ _) :
    classSet G S B 0 ∪ classSet G S B 1 ⊆ S)
  rw [card_union_of_disjoint hu] at hh
  have ht := div_le_div_of_nonneg_right (Nat.cast_le (α:=ℝ) |>.mpr hh) hN.le
  rw [Nat.cast_add,add_div] at ht
  rw [data_col _ _ _ _ (Nat.zero_le _)]
  refine ⟨h₁,?_⟩
  unfold tiltedColumn
  rw [if_neg Nat.one_ne_zero,one_mul,data_covered]
  unfold deficit
  rw [data_col G S B w hk]
  linarith only [ht]

theorem data_tilt (G : Graph n) (S B : Finset (Fin n)) (w : ℝ)
    {i : ℕ} (hi : i ≤ K d) :
    tiltedColumn (data G S B w d) i = profile G S B d (w/(1+w)) i := by
  rw [tiltedColumn,data_col _ _ _ _ hi]
  rfl

theorem violation (r : SharpDegree d) (hn : 0 < n) (hs : Scale d s) (ht : Turn d s β)
    (hl : power d (-0.01) ≤ w) (hu : w ≤ exp (β-power d (-0.2)))
    (hS : (S.card:ℝ) ≤ 2*L d*N n d) (hS' : (S.card:ℝ) ≤ (s+eps d)*N n d)
    (hB : (B.card:ℝ) ≤ 0.02*L d*N n d) :
    ∃ j, eps d < gapTest j (data G S B w d) := by
  have hd := r.hd
  have hN : 0 < N n d := by unfold N; positivity
  have hw : 0 < w := lt_of_lt_of_le (by unfold power; positivity) hl
  let x := data G S B w d
  have hlo : -0.01*L d ≤ log w := by
    have h := Real.log_le_log (by unfold power; positivity) hl
    rw [power,log_rpow (Nat.cast_pos.mpr hd)] at h
    exact h
  have hup := (log_le_iff_le_exp hw).mpr hu
  have hf : 0 < activity x := by
    change 0 < (d:ℝ)*w*exp _
    positivity
  have hh : Transition.h (log w) = w/(1+w) := by rw [Transition.h,exp_log hw]
  have ha := anchor_load (w:=w) G S B hn hd r.ks.1
  by_contra! h
  apply no_near r (s:=s) (β:=β) (b:=log w) (a:=x.2.2.2.1) (R:=column x 0)
    (q:=(S.card:ℝ)/N n d) (F:=activity x) (x:=tiltedColumn x)
  refine ⟨hs,ht,hlo,hup,?_,ha.1,(div_le_iff₀ hN).mpr hS,(div_le_iff₀ hN).mpr hS',
    ha.2,?_,(div_le_iff₀ hN).mpr hB,hf,?_,?_,?_,?_⟩
  · exact div_nonneg (Nat.cast_nonneg _) hN.le
  · rw [tiltedColumn,if_pos rfl,hh]
    rfl
  · change log ((d:ℝ)*w*exp (-x.2.2.2.1-w/(1+w)*column x 0)) = _
    rw [log_mul (by positivity) (exp_pos _).ne',log_mul (Nat.cast_ne_zero.mpr hd.ne') hw.ne',
      log_exp,hh,L]
    ring
  · exact sub_le_iff_le_add'.mp (h none)
  · intro i hi
    have hh := sub_le_iff_le_add'.mp (h (some (some ⟨i,hi⟩)))
    change activity x*(tiltedColumn x i-eps d) ≤ ((i:ℝ)+1)*column x (i+1)+eps d at hh
    rw [show tiltedColumn x (i+1) = column x (i+1) by simp [tiltedColumn]]
    exact hh
  · intro hc
    change covered x ≤ 0.05*L d at hc
    have hh := h (some none)
    change activity x * (weightedExcess d (tiltedColumn x)-eps d) -
      (covered x - 3*x.2.2.2.1 + 3*eps d + penalty d*max (covered x-0.05*L d) 0) ≤ eps d at hh
    rw [max_eq_right (sub_nonpos.mpr hc),mul_zero,add_zero] at hh
    change _ ≤ covered x - 3*x.2.2.2.1 + 4*eps d
    linarith only [hh]

end
end Transition.EscapeMarks
#print axioms Transition.EscapeMarks.violation
