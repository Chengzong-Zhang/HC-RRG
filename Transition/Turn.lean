import Transition.RootSpec
namespace Transition
open Real Filter Set
noncomputable section

variable {d : ℕ} {s b c : ℝ}
theorem slope_strict (hl : 100000000 ≤ L d) (hs : 1.99 * L d ≤ s)
    (hb : 0 ≤ b) (hc : c ≤ Real.log 1.05) (hbc : b < c)
    {x : ℝ} (hx : x ∈ Icc (1/L d) (4/L d)) : slope d s x c < slope d s x b := by
  have hl' : 0 < L d := by linarith
  have hx0 : 0 < x := (by positivity : 0 < 1/L d).trans_le hx.1
  have hx1 : x ≤ 0.1 := hx.2.trans ((div_le_iff₀ hl').mpr (by linarith))
  have he : exp (c-x) ≤ 1.05 :=
    (Real.exp_le_exp.mpr (show c-x ≤ Real.log 1.05 by linarith)).trans_eq
      (Real.exp_log (by norm_num))
  have he' : exp (b-x) ≤ 1.05 := (Real.exp_le_exp.mpr (by linarith : b-x ≤ c-x)).trans he
  have ht : 0.9 ≤ exp (b-x) := by linarith [Real.add_one_le_exp (b-x)]
  have hdif := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (c-b)) (exp_pos (b-x)).le
  rw [← Real.exp_add, show c-b+(b-x) = c-x by ring] at hdif
  have hd : 0.1*(c-b) ≤ h (c-x) - h (b-x) := by
    unfold h
    rw [div_sub_div _ _ (by positivity) (by positivity), le_div_iff₀ (by positivity)]
    have hp := mul_le_mul (by linarith : 1 + exp (c-x) ≤ 2.05)
      (by linarith : 1 + exp (b-x) ≤ 2.05) (by positivity) (by norm_num)
    have ha := mul_le_mul_of_nonneg_left hp (by linarith : 0 ≤ 0.1*(c-b))
    have hb' := mul_le_mul_of_nonneg_left ht (sub_nonneg.mpr hbc.le)
    linarith
  have h1 := mul_le_mul_of_nonneg_left hd (by linarith : 0 ≤ s)
  have h2 := mul_lt_mul_of_pos_right (show 10 < s by linarith) (sub_pos.mpr hbc)
  unfold slope
  linarith

theorem turn_le (hl : 100000000 ≤ L d) (hs : 1.99 * L d ≤ s)
    (hb : Turn d s b) (hc : Turn d s c) : c ≤ b := by
  obtain ⟨x,hx,he⟩ := hb.2.2.2
  by_contra! h
  exact not_lt.mpr (hc.2.2.1 x hx) ((slope_strict hl hs hb.1.le hc.2.1.le h hx).trans_eq he)

theorem turn_unique (hl : 100000000 ≤ L d) (hs : 1.99 * L d ≤ s)
    (hb : Turn d s b) (hc : Turn d s c) : b = c :=
  le_antisymm (turn_le hl hs hc hb) (turn_le hl hs hb hc)

/-- Compact minimum, with the logarithm extended continuously away from the box. -/
theorem slope_minimum (hl : 0 < L d) (s : ℝ) :
    ∃ m : ℝ → ℝ, Continuous m ∧ ∀ b, ∃ x ∈ Icc (1/L d) (4/L d),
      m b = slope d s x b ∧ ∀ y ∈ Icc (1/L d) (4/L d), m b ≤ slope d s y b := by
  let K := Icc (1/L d) (4/L d)
  let F : ℝ → ℝ → ℝ := fun b x => slope d s (max (1/L d) x) b
  have hk : K.Nonempty := nonempty_Icc.mpr (div_le_div_of_nonneg_right (by norm_num) hl.le)
  have hK : IsCompact K := isCompact_Icc
  have hf : Continuous (Function.uncurry F) := by
    let u : ℝ × ℝ → ℝ := fun z => max (1/L d) z.2
    have hu : Continuous u := continuous_const.max continuous_snd
    have hu' : ∀ z, u z ≠ 0 := fun z =>
      ne_of_gt ((by positivity : 0 < 1/L d).trans_le (le_max_left _ _))
    have he := (continuous_fst.sub hu).rexp
    exact (((continuous_const.sub (hu.log hu')).add continuous_fst).sub hu).sub
      (continuous_const.mul (he.div (continuous_const.add he) fun _ => by positivity))
  refine ⟨fun b => sInf (F b '' K), hK.continuous_sInf (f := F) hf, fun b => ?_⟩
  have hc : Continuous (F b) := hf.comp (continuous_const.prodMk continuous_id)
  obtain ⟨x,hx,hval,hmin⟩ := hK.exists_sInf_image_eq_and_le hk hc.continuousOn
  have E (y : ℝ) (hy : y ∈ K) : F b y = slope d s y b := by
    simp only [F, max_eq_right hy.1]
  exact ⟨x,hx,hval.trans (E x hx),fun y hy =>
    hval.le.trans ((hmin y hy).trans_eq (E y hy))⟩
end
end Transition
