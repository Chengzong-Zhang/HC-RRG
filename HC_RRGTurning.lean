import Transition.PaperProof
import Transition.GeometryExpansion

namespace HC_RRG
open Filter Real Set Transition
noncomputable section
set_option maxHeartbeats 700000

/-- Revised B.4. The minimum is attained at a unique point, and one
absolute constant bounds the two errors for every sufficiently large degree. -/
def TurningPoint : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ᶠ d : ℕ in atTop,
    ∀ s : ℝ, Native192.base d s →
      (∃! b : ℝ, Native192.turn d s b) ∧
      ∀ b : ℝ, Native192.turn d s b →
        |b - 4*Real.log (L d)/L d| ≤ C*(Real.log (L d))^2/(L d)^2 ∧
        (∃! a : ℝ, a ∈ Icc (1/L d) (4/L d) ∧ slope d s a b = 0) ∧
        ∀ a : ℝ, a ∈ Icc (1/L d) (4/L d) → slope d s a b = 0 →
          |a - 2/L d| ≤ C*Real.log (L d)/(L d)^2

private theorem quadratic_lower {d : ℕ} {s b a x : ℝ} (hc : SigmaCenter d s 1 b a)
    (hx : x ∈ Icc (1/L d) (4/L d)) :
    (L d)^2*(x-a)^2/64 ≤ sigmaSlope d s 1 b x := by
  have hl := hc.hl
  have hp : 0 < L d := by linarith
  have h0 : 0 < 1/L d := by positivity
  have hseg (u : ℝ) (hu : u ∈ Icc (0:ℝ) 1) : a+u*(x-a) ∈ Icc (1/L d) (4/L d) := by
    constructor
    · linarith [mul_le_mul_of_nonneg_left hx.1 hu.1,
        mul_le_mul_of_nonneg_left hc.ha.1 (sub_nonneg.mpr hu.2)]
    · linarith [mul_le_mul_of_nonneg_left hx.2 hu.1,
        mul_le_mul_of_nonneg_left hc.ha.2 (sub_nonneg.mpr hu.2)]
  obtain ⟨u,hu,he⟩ := quadratic_mvt (sigmaSlope d s 1 b)
    (fun y => slopeX s y b + (1-1)) (fun y => 1/y^2 - s*logisticDD (b-y))
    a (x-a) (fun u h => sigma_deriv _ _ _ _ (h0.trans_le (hseg u h).1))
    (fun u h => (slope_xx_deriv _ _ (h0.trans_le (hseg u h).1)).add_const _)
  rw [add_sub_cancel,hc.hz,hc.hx,zero_mul,zero_add,zero_add] at he
  let y := a+u*(x-a)
  have hb : (L d)^2/32 ≤ 1/y^2 - s*logisticDD (b-y) := by
    have hi := inv_anti₀ (h0.trans_le (hseg u hu).1) (hseg u hu).2
    rw [inv_div] at hi
    change L d/4 ≤ y⁻¹ at hi
    have hd := mul_le_mul_of_nonneg_left (abs_le.mp (logisticDD_bound (b-y))).2 hc.hs.1.le
    rw [one_div,← inv_pow]
    nlinarith [pow_le_pow_left₀ (by positivity) hi 2,(scale_sandwich hc.hd hl hc.hs).2.1]
  linarith only [he,mul_le_mul_of_nonneg_right hb (sq_nonneg (x-a))]

private theorem minimizer_error {d : ℕ} {s b a : ℝ} (hc : SigmaCenter d s 1 b a)
    (hu : 10 ≤ Real.log (L d)) : |a-2/L d| ≤ 160*Real.log (L d)/(L d)^2 := by
  have hl := hc.hl
  have hp : 0 < L d := by linarith
  have hlog : 0 ≤ Real.log (L d) := by linarith
  let x := 2/L d
  have hx : x ∈ Icc (1/L d) (4/L d) :=
    ⟨div_le_div_of_nonneg_right (by norm_num) hp.le,
      div_le_div_of_nonneg_right (by norm_num) hp.le⟩
  have hmin := hc.min_error hu
  change |sigmaSlope d s 1 b x| * (L d)^2 ≤ 400 * (Real.log (L d))^2 at hmin
  rw [abs_of_nonneg (hc.minimum hx)] at hmin
  have hq := (mul_le_mul_of_nonneg_right (quadratic_lower hc hx) (sq_nonneg (L d))).trans hmin
  apply (le_div_iff₀ (pow_pos hp 2)).mpr
  apply (sq_le_sq₀ (by positivity) (by positivity)).mp
  change (|a-x| * (L d)^2)^2 ≤ (160*Real.log (L d))^2
  rw [mul_pow,sq_abs,show (a-x)^2 = (x-a)^2 by ring]
  linarith only [hq]

private theorem leading_turn_error {d : ℕ} {s b a : ℝ} (hc : SigmaCenter d s 1 b a)
    (hu : 10 ≤ Real.log (L d)) : |b-4*Real.log (L d)/L d| ≤ 160*(Real.log (L d))^2/(L d)^2 := by
  let l := L d
  let u := Real.log l
  let q := turnTerm u (Real.log 2) 1
  have hl : 100000000 ≤ l := hc.hl
  have hp : 0 < l := by linarith
  have hlog : 10 ≤ u := hu
  have hu0 : 0 ≤ u := by linarith
  have hk0 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hk1 : Real.log 2 ≤ 1 := by
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]
  have hq : |q| ≤ 8*u^2 := by
    unfold q turnTerm
    have hp0 := mul_nonneg hk0 (show 0 ≤ u-1 by linarith)
    have hp1 := mul_le_mul_of_nonneg_right hk1 (show 0 ≤ u-1 by linarith)
    rw [abs_of_nonneg (by nlinarith [sq_nonneg u])]
    nlinarith [mul_nonneg hu0 (show 0 ≤ u-1 by linarith)]
  have hr : 3000*u^3/l^3 ≤ 3*u^2/l^2 := by
    have hratio : 3000*u/l ≤ 3 := (div_le_iff₀ hp).mpr (by linarith [log_large hl])
    calc
      3000*u^3/l^3 = (u^2/l^2)*(3000*u/l) := by field_simp; ring
      _ ≤ (u^2/l^2)*3 := mul_le_mul_of_nonneg_left hratio (by positivity)
      _ = 3*u^2/l^2 := by ring
  have he : |b-(4*u/l+q/l^2)| ≤ 3000*u^3/l^3 := sigma_expansion hc hu
  have hq' : |q/l^2| ≤ 8*u^2/l^2 := by
    rw [abs_div,abs_of_pos (pow_pos hp 2)]
    exact div_le_div_of_nonneg_right hq (by positivity)
  change |b-4*u/l| ≤ 160*u^2/l^2
  calc
    |b-4*u/l| = |(b-(4*u/l+q/l^2))+q/l^2| := congrArg abs (by ring)
    _ ≤ |b-(4*u/l+q/l^2)| + |q/l^2| := abs_add_le _ _
    _ ≤ 3*u^2/l^2 + 8*u^2/l^2 := add_le_add (he.trans hr) hq'
    _ = 11*(u^2/l^2) := by ring
    _ ≤ 160*(u^2/l^2) := mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
    _ = 160*u^2/l^2 := by ring

theorem turningPoint : TurningPoint := by
  refine ⟨160,by norm_num,?_⟩
  filter_upwards [Native192.thresholds_of thresholds_proved,large_degree,
    (Real.tendsto_log_atTop.comp geom_log).eventually (eventually_ge_atTop 10)] with d ht hd hlog
  intro s hs
  refine ⟨ht.2 s hs,?_⟩
  intro b hb
  have hturn := Relaxed.Native51.critical_one.mp hb
  obtain ⟨a,ha⟩ := sigma_exists hd.1 hd.2 hs (Or.inl ⟨rfl,hturn⟩)
  have hza : slope d s a b = 0 := by simpa [sigmaSlope] using ha.hz
  have hunique (x : ℝ) (hx : x ∈ Icc (1/L d) (4/L d)) (hz : slope d s x b = 0) : x = a := by
    have hq := quadratic_lower ha hx
    have hzx : sigmaSlope d s 1 b x = 0 := by simpa [sigmaSlope] using hz
    rw [hzx] at hq
    by_contra hne
    have hp : 0 < L d := by linarith [hd.2]
    have hpos : 0 < (L d)^2*(x-a)^2/64 :=
      div_pos (mul_pos (pow_pos hp 2) (sq_pos_of_ne_zero (sub_ne_zero.mpr hne))) (by norm_num)
    exact (not_lt_of_ge hq) hpos
  refine ⟨leading_turn_error ha hlog, ⟨a,⟨ha.ha,hza⟩,fun x hx => hunique x hx.1 hx.2⟩,?_⟩
  intro x hx hz
  rw [hunique x hx hz]
  exact minimizer_error ha hlog

end
end HC_RRG

#print axioms HC_RRG.turningPoint
