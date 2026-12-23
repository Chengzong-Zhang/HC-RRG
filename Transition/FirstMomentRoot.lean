import Transition.RelaxedAnchorExponent
import Transition.GeometryTaylor
import Transition.GeometryScale
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog

namespace Transition.Relaxed

noncomputable section
open Filter Real Set
open scoped Topology

def edgeCostDeriv (p : ℝ) := Real.log (1-2*p) - Real.log (1-p)

theorem edgeCost_deriv {p : ℝ} (hp : p < 1/2) :
    HasDerivAt edgeCost (edgeCostDeriv p) p := by
  have h₁ : 0 < 1-p := by linarith
  have h₂ : 0 < 1-2*p := by linarith
  have h₃ := (hasDerivAt_id' p).const_sub 1
  have h₄ := ((hasDerivAt_id' p).const_mul 2).const_sub 1
  convert (h₃.mul (h₃.log h₁.ne')).sub ((h₄.div_const 2).mul (h₄.log h₂.ne')) using 1
  unfold edgeCostDeriv
  field_simp [h₁.ne', h₂.ne']
  <;> ring

theorem edgeCostDeriv_deriv {p : ℝ} (hp : p < 1/2) :
    HasDerivAt edgeCostDeriv (-1/((1-p)*(1-2*p))) p := by
  have h₁ : 0 < 1-p := by linarith
  have h₂ : 0 < 1-2*p := by linarith
  have h₃ := (hasDerivAt_id' p).const_sub 1
  have h₄ := ((hasDerivAt_id' p).const_mul 2).const_sub 1
  convert (h₄.log h₂.ne').sub (h₃.log h₁.ne') using 1
  field_simp [h₁.ne', h₂.ne']
  <;> ring

theorem edgeCost_quadratic {p : ℝ} (hp : 0 ≤ p) (hu : p ≤ 1/10) :
    -p^2/2-3*p^3 ≤ edgeCost p ∧ edgeCost p ≤ -p^2/2 := by
  have hsub (u : ℝ) (hu : u ∈ Icc (0:ℝ) 1) : u*p ∈ Icc 0 p :=
    ⟨mul_nonneg hu.1 hp, mul_le_of_le_one_left hp hu.2⟩
  obtain ⟨u, hu', he⟩ := quadratic_mvt edgeCost edgeCostDeriv
    (fun t => -1/((1-t)*(1-2*t))) 0 p
    (fun u h => edgeCost_deriv (by linarith [(hsub u h).2]))
    (fun u h => edgeCostDeriv_deriv (by linarith [(hsub u h).2]))
  simp only [zero_add] at he
  rw [show edgeCost 0 = 0 by norm_num [edgeCost],
    show edgeCostDeriv 0 = 0 by norm_num [edgeCostDeriv], zero_mul, add_zero] at he
  let t := u*p
  obtain ⟨ht₀, ht₁⟩ := hsub u hu'
  change 0 ≤ t at ht₀
  change t ≤ p at ht₁
  have ht₂ : t ≤ 1/10 := ht₁.trans hu
  let A := (1-t)*(1-2*t)
  have ha : 0 < A := mul_pos (by linarith) (by linarith)
  have hA : 1/2 ≤ A ∧ A ≤ 1 := by
    constructor
    · unfold A
      linarith [mul_le_mul (show (9/10:ℝ) ≤ 1-t by linarith)
        (show (8/10:ℝ) ≤ 1-2*t by linarith) (by norm_num) (show 0 ≤ 1-t by linarith)]
    · unfold A
      exact mul_le_one₀ (by linarith) (by linarith) (by linarith)
  have hr : -1-6*p ≤ -1/A ∧ -1/A ≤ -1 := by
    constructor
    · rw [le_div_iff₀ ha]
      have hc : 1 ≤ A + 6*p*A := by
        have hh := mul_le_mul_of_nonneg_left hA.1 (show 0 ≤ 6*p by positivity)
        unfold A at *
        nlinarith only [hh, ht₁, sq_nonneg t]
      linarith only [hc, show (-1-6*p)*A = -(A+6*p*A) by ring]
    · rw [div_le_iff₀ ha]
      linarith [hA.2]
  rw [zero_add] at he
  change edgeCost p = (-1/A)*p^2/2 at he
  rw [he]
  constructor
  · linarith only [mul_le_mul_of_nonneg_right hr.1 (sq_nonneg p)]
  · linarith only [mul_le_mul_of_nonneg_right hr.2 (sq_nonneg p)]

def firstMomentRate (d : ℕ) (p : ℝ) :=
  -p*Real.log p - (1-p)*Real.log (1-p) + d*edgeCost p

def firstMomentLeading (d : ℕ) (x : ℝ) :=
  x*(1+L d-Real.log x)-x^2/2

theorem firstMomentRate_bounds {d : ℕ} {x : ℝ} (hd : 0 < d)
    (hx : 0 < x) (hu : x/d ≤ 1/10) :
    firstMomentLeading d x - (x^2+3*x^3)/d ≤ d*firstMomentRate d (x/d) ∧
    d*firstMomentRate d (x/d) ≤ firstMomentLeading d x := by
  have hd' : 0 < (d:ℝ) := Nat.cast_pos.mpr hd
  let p := x/(d:ℝ)
  have hp : 0 < p := div_pos hx hd'
  have h₀ : 0 < 1-p := by linarith
  have h₁ := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos h₀) h₀.le
  have h₂ := mul_le_mul_of_nonneg_left (Real.one_sub_inv_le_log_of_pos h₀) h₀.le
  have he : (1-p)*(1-(1-p)⁻¹) = -p := by field_simp; ring
  rw [he] at h₂
  obtain ⟨he₁, he₂⟩ := edgeCost_quadratic hp.le hu
  have hlow : -p*Real.log p+p-p^2 + d*(-p^2/2-3*p^3) ≤ firstMomentRate d p := by
    unfold firstMomentRate
    linarith only [h₁, mul_le_mul_of_nonneg_left he₁ hd'.le]
  have hhigh : firstMomentRate d p ≤ -p*Real.log p+p + d*(-p^2/2) := by
    unfold firstMomentRate
    linarith only [h₂, mul_le_mul_of_nonneg_left he₂ hd'.le]
  have hlog : Real.log p = Real.log x - L d := Real.log_div hx.ne' hd'.ne'
  rw [hlog] at hlow hhigh
  have hl := mul_le_mul_of_nonneg_left hlow hd'.le
  have hh := mul_le_mul_of_nonneg_left hhigh hd'.le
  unfold p at hl hh
  unfold firstMomentLeading
  constructor
  · convert hl using 1
    field_simp
    <;> ring
  · convert hh using 1
    field_simp
    <;> ring

theorem firstMomentRate_continuous (d : ℕ) : Continuous (firstMomentRate d) := by
  unfold firstMomentRate edgeCost
  have h₁ := Real.continuous_mul_log.comp
    (continuous_const.sub continuous_id : Continuous (fun p : ℝ => 1-p))
  have h₂ := (Real.continuous_mul_log.comp
    (continuous_const.sub (continuous_const.mul continuous_id) :
      Continuous (fun p : ℝ => 1-2*p))).div_const 2
  convert (Real.continuous_mul_log.neg.sub h₁).add
    ((continuous_const : Continuous (fun _ : ℝ => (d:ℝ))).mul (h₁.sub h₂)) using 1
  ext p
  simp only [Function.comp_apply]
  ring

private theorem leading_at_scale {d : ℕ} {s x : ℝ} (hd : 0 < d) (hs : Scale d s) :
    firstMomentLeading d x = x*((s-x)/2 + (Real.log s - Real.log x)) := by
  unfold firstMomentLeading
  linear_combination x * ((scale_eq hd hs.1).mp hs).symm

def FirstMomentRoot : Prop :=
  ∀ᶠ d : ℕ in atTop, ∀ s, Scale d s →
    ∃ p : ℝ, 0 < p ∧ p < 1/2 ∧ firstMomentRate d p = 0 ∧
      s-100*(L d)^2/d ≤ d*p ∧ d*p ≤ s

theorem firstMomentRoot_proved : FirstMomentRoot := by
  have hsmall : Tendsto (fun d : ℕ => L d/d) atTop (𝓝 0) :=
    Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp
      (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [large_degree, hsmall.eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1/1000))]
    with d hd hds s hs
  have hd' : 0 < (d:ℝ) := Nat.cast_pos.mpr hd.1
  have hp : 0 < L d := by linarith [hd.2]
  have hs' := scale_sandwich hd.1 hd.2 hs
  let x := s - 100*(L d)^2/d
  have hx₁ : L d ≤ x := by
    have h := mul_le_mul_of_nonneg_left hds.le (show 0 ≤ 100*L d by positivity)
    rw [show 100*L d*(L d/d) = 100*(L d)^2/d by ring] at h
    unfold x
    linarith only [hs'.1, h, hp]
  have hx₂ : x ≤ s := sub_le_self _ (by positivity)
  have hsd : s/d ≤ 1/10 := by
    calc
      s/d ≤ 2*(L d/d) := by rw [← mul_div_assoc]; exact div_le_div_of_nonneg_right hs'.2.1 hd'.le
      _ ≤ 1/10 := by linarith only [hds]
  have hxu : x/d ≤ 1/10 := (div_le_div_of_nonneg_right hx₂ hd'.le).trans hsd
  have hlo := (firstMomentRate_bounds hd.1 (hp.trans_le hx₁) hxu).1
  have hhi := (firstMomentRate_bounds hd.1 hs.1 hsd).2
  rw [leading_at_scale hd.1 hs] at hlo hhi
  have hxlog := Real.log_le_log (hp.trans_le hx₁) hx₂
  have hx₃ : x ≤ 2*L d := hx₂.trans hs'.2.1
  have hpower : x^2+3*x^3 ≤ 28*(L d)^3 := by
    nlinarith only [pow_le_pow_left₀ (hp.trans_le hx₁).le hx₃ 2,
      pow_le_pow_left₀ (hp.trans_le hx₁).le hx₃ 3,
      mul_nonneg (sq_nonneg (L d)) (show 0 ≤ L d-1 by linarith [hd.2])]
  have hscale : (L d)*((s-x)/2) = 50*(L d)^3/d := by unfold x; ring
  have hpos : 0 ≤ firstMomentRate d (x/d) := by
    apply nonneg_of_mul_nonneg_right _ hd'
    have h₁ := mul_le_mul_of_nonneg_right hx₁
      (div_nonneg (sub_nonneg.mpr hx₂) (by norm_num : (0:ℝ) ≤ 2))
    rw [hscale, mul_div_assoc] at h₁
    have h₂ := div_le_div_of_nonneg_right hpower hd'.le
    rw [mul_div_assoc] at h₂
    apply (sub_nonneg.mpr ?_).trans hlo
    calc
      (x^2+3*x^3)/d ≤ 28*(L d)^3/d := by rwa [mul_div_assoc]
      _ ≤ 50*((L d)^3/d) := by
        rw [mul_div_assoc]
        exact mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
      _ ≤ x*((s-x)/2) := h₁
      _ ≤ x*((s-x)/2 + (Real.log s - Real.log x)) :=
        mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (sub_nonneg.mpr hxlog))
          (hp.trans_le hx₁).le
  have hneg : firstMomentRate d (s/d) ≤ 0 := by
    apply nonpos_of_mul_nonpos_right _ hd'
    simpa using hhi
  obtain ⟨p, hp', he⟩ := intermediate_value_Icc'
    (div_le_div_of_nonneg_right hx₂ hd'.le) (firstMomentRate_continuous d).continuousOn
    (show (0:ℝ) ∈ Icc (firstMomentRate d (s/d)) (firstMomentRate d (x/d)) from ⟨hneg,hpos⟩)
  refine ⟨p, (div_pos (hp.trans_le hx₁) hd').trans_le hp'.1, by linarith [hp'.2, hsd], he, ?_, ?_⟩
  · rw [mul_comm (d:ℝ) p, ← div_le_iff₀ hd']
    exact hp'.1
  · rw [mul_comm (d:ℝ) p, ← le_div_iff₀ hd']
    exact hp'.2

end
end Transition.Relaxed

#print axioms Transition.Relaxed.firstMomentRate_bounds
#print axioms Transition.Relaxed.firstMomentRoot_proved
