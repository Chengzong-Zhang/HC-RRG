import Transition.Threshold
namespace Transition
open Real Filter Set
noncomputable section
variable {d : ℕ} {s b c : ℝ}

/-- At σ=0 the profile omits the -x term. -/
def RelaxTurn (d : ℕ) (s b : ℝ) : Prop :=
  0 < b ∧ b < Real.log 1.05 ∧
  (∀ x ∈ Icc (1/L d) (4/L d), 0 ≤ slope d s x b + x) ∧
  ∃ x ∈ Icc (1/L d) (4/L d), slope d s x b + x = 0

theorem relaxed_minimum (hl : 0 < L d) (s : ℝ) :
    ∃ m : ℝ → ℝ, Continuous m ∧ ∀ b, ∃ x ∈ Icc (1/L d) (4/L d),
      m b = slope d s x b + x ∧ ∀ y ∈ Icc (1/L d) (4/L d), m b ≤ slope d s y b + y := by
  let K := Icc (1/L d) (4/L d)
  let F : ℝ → ℝ → ℝ := fun b x => slope d s (max (1/L d) x) b + max (1/L d) x
  have hk : K.Nonempty := nonempty_Icc.mpr (div_le_div_of_nonneg_right (by norm_num) hl.le)
  have hK : IsCompact K := isCompact_Icc
  have hf : Continuous (Function.uncurry F) := by
    let u : ℝ × ℝ → ℝ := fun z => max (1/L d) z.2
    have hu : Continuous u := continuous_const.max continuous_snd
    have hu' : ∀ z, u z ≠ 0 := fun z =>
      ne_of_gt ((by positivity : 0 < 1/L d).trans_le (le_max_left _ _))
    have he := (continuous_fst.sub hu).rexp
    exact ((((continuous_const.sub (hu.log hu')).add continuous_fst).sub hu).sub
      (continuous_const.mul (he.div (continuous_const.add he) fun _ => by positivity))).add hu
  refine ⟨fun b => sInf (F b '' K), hK.continuous_sInf (f := F) hf, fun b => ?_⟩
  have hc : Continuous (F b) := hf.comp (continuous_const.prodMk continuous_id)
  obtain ⟨x,hx,hval,hmin⟩ := hK.exists_sInf_image_eq_and_le hk hc.continuousOn
  have E (y : ℝ) (hy : y ∈ K) : F b y = slope d s y b + y := by
    simp only [F, max_eq_right hy.1]
  exact ⟨x,hx,hval.trans (E x hx),fun y hy =>
    hval.le.trans ((hmin y hy).trans_eq (E y hy))⟩

theorem relaxed_le (hl : 100000000 ≤ L d) (hs : 1.99 * L d ≤ s)
    (hb : RelaxTurn d s b) (hc : RelaxTurn d s c) : c ≤ b := by
  obtain ⟨x,hx,he⟩ := hb.2.2.2
  by_contra! h
  linarith [hc.2.2.1 x hx, slope_strict hl hs hb.1.le hc.2.1.le h hx]

theorem relaxed_exists (hl : 100000000 ≤ L d) (hs : 1.99 * L d ≤ s)
    (hb : Turn d s b) : ∃ c, RelaxTurn d s c ∧ b < c := by
  have hl' : 0 < L d := by linarith
  have ha : 0 < 1/L d := by positivity
  have hu : 1/L d ≤ 0.001 := (div_le_iff₀ hl').mpr (by linarith)
  have hma : 0.04 < Real.log 1.05 := by
    have he := Real.one_sub_inv_le_log_of_pos (show (0:ℝ) < 1.05 by norm_num)
    norm_num at he
    linarith
  obtain ⟨m,hm,hmin⟩ := relaxed_minimum hl' s
  have hlo : 0 < m b := by
    obtain ⟨x,hx,he,_⟩ := hmin b
    linarith [hb.2.2.1 x hx,hx.1]
  have hhi : m 0.04 < 0 := by
    have hx : 1/L d ∈ Icc (1/L d) (4/L d) :=
      ⟨le_rfl,div_le_div_of_nonneg_right (by norm_num) hl'.le⟩
    have h1 : 0.508 ≤ h (0.04 - 1/L d) := by
      unfold h
      rw [le_div_iff₀ (by positivity)]
      linarith [Real.add_one_le_exp (0.04-1/L d)]
    obtain ⟨_,_,_,hbound⟩ := hmin 0.04
    apply lt_of_le_of_lt (hbound _ hx)
    rw [slope,one_div,Real.log_inv]
    rw [one_div] at h1
    linarith [log_large hl, mul_le_mul_of_nonneg_left h1 (by linarith : 0 ≤ s)]
  have hb0 : b ≤ 0.04 := by
    by_contra! ht
    obtain ⟨x,hx,he,_⟩ := hmin 0.04
    linarith [slope_strict hl hs (by norm_num) hb.2.1.le ht hx, hb.2.2.1 x hx,hx.1]
  obtain ⟨c,hc,he⟩ := intermediate_value_Icc' hb0 hm.continuousOn
    (show (0:ℝ) ∈ Icc (m 0.04) (m b) from ⟨hhi.le,hlo.le⟩)
  obtain ⟨x,hx,hval,hbound⟩ := hmin c
  refine ⟨c,⟨hb.1.trans_le hc.1,hc.2.trans_lt hma,
    fun y hy => he.symm.le.trans (hbound y hy),⟨x,hx,hval.symm.trans he⟩⟩,?_⟩
  exact lt_of_le_of_ne hc.1 (fun e => hlo.ne' ((congrArg m e).trans he))

def OrderedThresholds : Prop := ∀ᶠ d : ℕ in atTop, ∀ s, Scale d s →
  (∃! b, Turn d s b) ∧ (∃! c, RelaxTurn d s c) ∧
    ∀ b c, Turn d s b → RelaxTurn d s c → b < c

theorem ordered_thresholds : OrderedThresholds := by
  filter_upwards [large_degree,thresholds_proved] with d hd ht s hs
  obtain ⟨t,ht',hl,_⟩ := scale_exists_bounds hd.1 hd.2
  have he := scale_unique hd.1 ht' hs
  subst t
  obtain ⟨b,hb,hbu⟩ := ht.2 s hs
  obtain ⟨c,hc,hbc⟩ := relaxed_exists hd.2 hl hb
  have hcu (u) (hu : RelaxTurn d s u) : u = c :=
    le_antisymm (relaxed_le hd.2 hl hc hu) (relaxed_le hd.2 hl hu hc)
  exact ⟨ht.2 s hs,⟨c,hc,hcu⟩,fun x y hx hy => by rw [hbu x hx,hcu y hy]; exact hbc⟩
end
end Transition
#print axioms Transition.ordered_thresholds
