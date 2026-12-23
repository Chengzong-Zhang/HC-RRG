import Transition.RateRBlock
import Transition.GeometryVacancyRates

namespace Transition.Vacancy
noncomputable section
open P8Hardcore Real Finset Classical Filter
variable {n d : ℕ}

def rWeight (d : ℕ) : Palette d → ℝ
  | .none => 0
  | .some (a,_) => (a.val:ℝ)/(d:ℝ)^3

theorem r_range (hd : 0 < d) (a : Palette d) : 0 ≤ rWeight d a ∧ rWeight d a ≤ 1 := by
  rcases a with _|⟨i,b⟩
  · norm_num [rWeight]
  · refine ⟨by unfold rWeight; positivity,(div_le_one (by positivity : 0 < (d:ℝ)^3)).mpr ?_⟩
    exact_mod_cast Nat.le_of_lt_succ i.isLt

theorem r_paint (hd : 0 < d) (H : Finset (Fin n)) (w : Fin n → ℝ)
    (hw : ∀ i, 0 ≤ w i ∧ w i ≤ 1) (hs : ∀ i ∉ H, w i = 0) :
    rWeight d ∘ paint d H ∅ w = rounded d ∘ w := by
  funext i
  by_cases hi : i ∈ H
  · have hb : ⌊w i*d^3⌋₊ ≤ d^3 := by
      apply Nat.floor_le_of_le
      rw [Nat.cast_pow]
      exact mul_le_of_le_one_left (by positivity) (hw i).2
    simp only [Function.comp_apply,paint,if_pos hi,rWeight,min_eq_left hb,rounded]
  · simp [paint,hi,rWeight,hs i hi,rounded]

def rCap (d : ℕ) := 5*L d^11/d
def rError (d : ℕ) := L d^15/d

structure RReady (d : ℕ) : Prop where
  hd : 2 ≤ d
  hl : 100000000 ≤ L d
  hbig : 100000000*(L d)^22 ≤ d

theorem r_ready : ∀ᶠ d in atTop, RReady d := by
  filter_upwards [large_degree,eventually_ge_atTop 2,slack (by norm_num : (0:ℝ) < 1/11)]
    with d hd hd' hs
  have hp : 0 < (d:ℝ) := by exact_mod_cast hd.1
  have h := pow_le_pow_left₀ (by positivity) hs.le 11
  unfold power at h
  rw [← Real.rpow_mul_natCast hp.le,show (1/11:ℝ)*(↑(11:ℕ)) = 1 by norm_num,rpow_one] at h
  exact ⟨hd',hd.2,by linarith only [h,pow_nonneg (by linarith [hd.2] : 0 ≤ L d) 22]⟩

theorem r_rates (r : RReady d) : 0 ≤ rCap d ∧ rCap d ≤ 0.01 ∧
    0 < rError d ∧ rError d ≤ 1 ∧ 6*L d*rCap d+1/d < rError d/1760 := by
  have hL : 1 ≤ L d := by linarith [r.hl]
  have hl : 0 < L d := by linarith
  have hp : 0 < (d:ℝ) := by exact_mod_cast (show 0 < d by have := r.hd; omega)
  have h11 := pow_le_pow_right₀ hL (by decide : 11 ≤ 22)
  have h15 := pow_le_pow_right₀ hL (by decide : 15 ≤ 22)
  have h12 : 1 ≤ L d^12 := one_le_pow₀ hL
  have h13 := pow_le_pow_right₀ hL (by decide : 13 ≤ 15)
  unfold rCap rError
  refine ⟨by positivity, (div_le_iff₀ hp).mpr ?_,by positivity,(div_le_one hp).mpr ?_,?_⟩
  · linarith only [h11,r.hbig,hp]
  · linarith only [h15,r.hbig,hp]
  · rw [show 6*L d*(5*L d^11/d)+1/d = (30*L d^12+1)/d by ring,
      show L d^15/d/1760 = L d^15/1760/d by ring]
    apply div_lt_div_of_pos_right _ hp
    linarith only [h12,h13,mul_le_mul_of_nonneg_right r.hl (pow_nonneg hl.le 12)]

def rGrid (d n : ℕ) (G : Graph n) :=
  gridControl (rCap d) none
    (fun H f => shiftedControl d H f none (rWeight d) (rError d)) G

theorem r_grid_whp (r : RReady d) : WithHighProbabilityDegree d (rGrid d) := by
  have hd : 0 < d := by have := r.hd; omega
  letI : NeZero d := ⟨hd.ne'⟩
  obtain ⟨hc,hc',hb,hb',hr⟩ := r_rates r
  apply whp_support hd (paint_card r.hd) hc (by linarith) hr
  intro n hn H hH f hf
  obtain ⟨h₀,h₁,h₂⟩ := outside_half hn (by linarith : rCap d ≤ 1/2) H hH
  refine (graph_shifted_control H f none hf (rWeight d) (r_range hd) hb hb').trans
    (slot_risk h₂ _ _ ?_)
  linarith only [mul_le_mul_of_nonneg_right h₁ hb.le]

end
end Transition.Vacancy
#print axioms Transition.Vacancy.r_grid_whp
