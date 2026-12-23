import Transition.BarrierIntegrate
namespace Transition
noncomputable section
open Real Filter Set MeasureTheory
open scoped Topology

variable {d : ℕ} {s B a b x δ p q : ℝ}

def profileWitness (d : ℕ) (s b δ p : ℝ) : Prop :=
  ∃ x ∈ Ioc (0:ℝ) 0.15,
    slope d s x b ≤ δ ∧ |p - (L d+b-Real.log x)| ≤ δ

theorem witness_inside (hc : Critical d s B a)
    (hb : 0 ≤ b) (hu : b+δ ≤ 0.05) (hδ : 0 < δ)
    (hx : x ∈ Ioc (0:ℝ) 0.15) (hs : slope d s x b ≤ δ) :
    x ∈ Ioc (0:ℝ) 0.09 ∧ slope d s x (b+δ) < 0 ∧ B < b+δ := by
  have hl := hc.hl
  obtain ⟨hlo,hhi,_⟩ := scale_sandwich hc.hd hl hc.hs
  have hx' : x ∈ Ioc (0:ℝ) 0.09 := by
    refine ⟨hx.1,?_⟩
    by_contra! ht
    have he := Real.add_one_le_exp (-(b-x))
    rw [Real.exp_neg] at he
    have hw := mul_le_mul_of_nonneg_right he (Real.exp_pos (b-x)).le
    rw [inv_mul_cancel₀ (exp_pos _).ne'] at hw
    have hh : h (b-x) ≤ 0.495 := by
      unfold h
      rw [div_le_iff₀ (by positivity)]
      nlinarith [exp_pos (b-x)]
    unfold slope at hs
    linarith [mul_le_mul_of_nonneg_left hh hc.hs.1.le,hx.2,Real.log_le_sub_one_of_pos hx.1]
  have hneg : slope d s x (b+δ) < 0 := by
    have he := slope_upper_shift hl hlo hb hδ (by linarith) hx'
    linarith [mul_le_mul_of_nonneg_right hl hδ.le]
  refine ⟨hx',hneg,?_⟩
  rcases lt_trichotomy (b+δ) B with h|h|h
  · have ht := turn_nonneg hl hlo hhi hc.hb hx'
    have hB := hc.hb.2.1
    have he := slope_upper_shift hl hlo (add_nonneg hb hδ.le) (sub_pos.mpr h)
      (by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<1.05)]) hx'
    rw [add_sub_cancel] at he
    linarith [mul_pos hc.pos (sub_pos.mpr h)]
  · rw [h] at hneg
    exact False.elim (hneg.not_le (turn_nonneg hl hlo hhi hc.hb hx'))
  exact h

theorem occupation_window (hc : Critical d s B a)
    (hb : 0 ≤ b) (hu : b+δ ≤ 0.05) (hδ : 0 < δ)
    (hp : p ≤ L d ∨ profileWitness d s b δ p)
    (hq : profileWitness d s b δ q) :
    B < b+δ ∧ p-q ≤ integralWidth d s (b+δ) + 2*δ := by
  obtain ⟨x,hx,hs,hq⟩ := hq
  obtain ⟨hx',hneg,hB⟩ := witness_inside hc hb hu hδ hx hs
  obtain ⟨l,r,hr⟩ := roots_exist hc (sub_pos.mpr hB) (by linarith)
  rw [add_sub_cancel] at hr
  have hm := hr.inside hx' hneg
  have hh : L d+b-Real.log r-δ ≤ q := by
    linarith [(abs_le.mp hq).1,Real.log_lt_log hx.1 hm.2]
  have ha : p ≤ L d+b-Real.log l+δ := by
    rcases hp with h|⟨y,hy,he,hp⟩
    · linarith [Real.log_le_sub_one_of_pos hr.lo,hr.lr,hr.hi]
    obtain ⟨hy',hneg',_⟩ := witness_inside hc hb hu hδ hy he
    linarith [(abs_le.mp hp).2,Real.log_lt_log hr.lo (hr.inside hy' hneg').1]
  refine ⟨hB,?_⟩
  rw [integralWidth_eq hc.hd hc.hl hc.hs ⟨by linarith,by linarith⟩ hr,
    Real.log_div (hr.lo.trans hr.lr).ne' hr.lo.ne']
  linarith

end
end Transition
