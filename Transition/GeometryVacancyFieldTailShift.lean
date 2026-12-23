import Transition.GeometryVacancyFieldTailSupport
import Transition.GeometryVacancyFieldMiddleExterior
import Transition.GeometryVacancyFieldProjection

namespace Transition.Band
noncomputable section
open Classical Finset Filter MeasureTheory Real P8Hardcore Vacancy

/-- The low row and strong neighbors are disjoint terms of the same branch equation. -/
theorem Aligned.shifted_tail_row {d : ℕ} {l τ α a : ℝ} {z : Star d}
    (hz : Aligned l z) (hl : 0 < l) (hτα : τ ≤ α) (haα : a ≤ α) :
    (∑ j, lower τ (z.2 j))/(1-z.1) +
      a*(∑ j, tailIndicator (fun p => α < p) (z.2 j)) ≤ Field.z l z.1 := by
  obtain ⟨hp,hp',hn,he⟩ := hz.equation hl
  have hq : 0 < 1-z.1 := sub_pos.mpr (hp'.trans_lt
    ((div_lt_one (by positivity)).mpr (by linarith)))
  rw [he,sum_div,mul_sum,← sum_add_distrib]
  refine sum_le_sum fun j _ => ?_
  by_cases hj : τ < z.2 j
  · simp only [lower,if_pos hj,zero_div,zero_add]
    refine le_trans ?_ (Field.phi_lower hp.le (hn j).1.le (hn j).2.2)
    by_cases hh : α < z.2 j
    · simpa [tailIndicator,hh] using haα.trans hh.le
    · simpa [tailIndicator,hh] using (hn j).1.le
  · have hh : ¬ α < z.2 j := fun hh => hj (hτα.trans_lt hh)
    simp only [lower,tailIndicator,if_neg hj,if_neg hh,mul_zero,add_zero,Field.phi]
    have hpos : 0 < 1-z.2 j/(1-z.1) :=
      sub_pos.mpr ((div_lt_one hq).mpr (by linarith [(hn j).2.2]))
    linarith only [log_le_sub_one_of_pos hpos]

private theorem logistic_le_of_le {a b : ℝ} (hab : a ≤ b) : h a ≤ h b :=
  sub_nonpos.mp ((Field.logistic_shift (by norm_num : (0:ℝ) ≤ 0)
    (sub_nonpos.mpr hab)).trans le_rfl)

theorem Aligned.shifted_tail_site {d : ℕ} {l τ α C m : ℝ} {z : Star d}
    (hz : Aligned l z) (hl : 0 < l) (hl' : l ≤ 1.05) (hC : 1 ≤ C)
    (hτα : τ ≤ α) (hα : jointSmall C ≤ α) (hp : α < z.1) :
    let a := jointSmall C
    let k := ∑ j, tailIndicator (fun p => α < p) (z.2 j)
    let Q := ∑ j, lower τ (z.2 j)
    k ≤ (jointDegree C:ℝ) ∧ z.1+a^2*k/3 ≤ h (log l) ∧
      ((1-z.1)*m ≤ Q →
        z.1 ≤ h (log l-m-a*k) ∧ z.1+a^2*k/3 ≤ h (log l-max 0 m)) := by
  intro a k Q
  obtain ⟨hp₀,hp₁,hn,he⟩ := hz.equation hl
  have hlt : z.1 < 1 := hp₁.trans_lt ((div_lt_one (by positivity)).mpr (by linarith))
  have ha : 0 < a := by unfold a jointSmall; positivity
  have hk : 0 ≤ k := sum_nonneg fun j _ => by unfold tailIndicator; split <;> norm_num
  have hQ : 0 ≤ Q := sum_nonneg fun j _ => by
    unfold lower
    split
    · exact le_rfl
    · exact (hn j).1.le
  have hrow := hz.shifted_tail_row hl hτα hα
  change Q/(1-z.1)+a*k ≤ Field.z l z.1 at hrow
  have hlog := Field.logistic_z hl hp₀ hlt
  have hact : exp (log l) ≤ 1.05 := by rwa [exp_log hl]
  have hbase := joint_site_loss hC hact hk
    (le_trans (le_add_of_nonneg_left (div_nonneg hQ (by linarith))) hrow)
    (hlog.symm ▸ hα.trans hp.le)
  rw [hlog] at hbase
  refine ⟨hbase.1,by linarith only [hbase.2],?_⟩
  intro hg
  have hh : max 0 m ≤ Q/(1-z.1) := max_le (div_nonneg hQ (by linarith))
    ((le_div_iff₀ (sub_pos.mpr hlt)).mpr (by simpa [mul_comm] using hg))
  have hm : a*k ≤ Field.z l z.1-max 0 m := by linarith only [hrow,hh]
  have heq : log l-max 0 m-(Field.z l z.1-max 0 m) = log l-Field.z l z.1 := by ring
  have hab : exp (log l-max 0 m) ≤ 1.05 :=
    (exp_le_exp.mpr (sub_le_self _ (le_max_left _ _))).trans hact
  have hpen := (joint_site_loss hC hab hk hm (by rw [heq,hlog]; exact hα.trans hp.le)).2
  rw [heq,hlog] at hpen
  exact ⟨hlog ▸ logistic_le_of_le (by linarith only [hm,le_max_right (0:ℝ) m]),
    by linarith only [hpen]⟩

variable {Ω : Type} [MeasurableSpace Ω] {ν : Measure Ω} [IsProbabilityMeasure ν]
  {d : ℕ} {p : Ω → Star d} {C l τ α s : ℝ}

/-- The shifted mass estimate with the full strong-set edge penalty. The
unshifted pointwise penalty bounds the cost of each exceptional root by one. -/
theorem tail_shifted_mass (hp : Measurable p) (ha : ∀ᵐ ω ∂ν, Aligned l (p ω))
    (hC : 1 ≤ C) (rdy : Ready d (jointSmall C/10000)) (hs : Scale d s)
    (hl : 0 < l) (hl' : l ≤ 1.05) (hα : jointSmall C ≤ α)
    (hα' : α ≤ 2*jointSmall C) (hτα : τ ≤ α) :
    let β := jointSmall C/10000
    let A := tailIndicator (fun z => α < z)
    let T := tailIndicator (fun z => τ < z ∧ z ≤ α)
    let r := (d:ℝ)*(∫ ω, starCount A (p ω) ∂ν)
    let u := (d:ℝ)*(∫ ω, starCount T (p ω) ∂ν)
    let t := (d:ℝ)*(∫ ω, starCut A A (p ω) ∂ν)/2
    let B := (d:ℝ)*(∫ ω, upper τ (p ω).1 ∂ν)
    let M := (d:ℝ)*(∫ ω, lower τ (p ω).1 ∂ν)
    let m := M-√(y d β)
    let E := fun ω => if τ < (p ω).1 ∧
      (∑ j, lower τ ((p ω).2 j)) < (1-(p ω).1)*m then (1:ℝ) else 0
    r+u/2 ≤ s+2*jointKappa C*t+power d (-jointKappa C/3) →
    0.985*L d ≤ B → (d:ℝ)*(∫ ω, E ω ∂ν) ≤ 2*y d β →
    0.48 < h (log l-m) ∧
      B ≤ h (log l-m)*r-(2/3)*(jointSmall C)^2*t+2*jointSmall C*u+2*y d β ∧
      0.48 ≤ h (log l-max 0 m) ∧
      B ≤ h (log l-max 0 m)*s+power d (-jointKappa C/3)+2*y d β := by
  intro β A T r u t B M m E hj hB hE
  let a := jointSmall C
  let K : ℝ := jointDegree C
  let θ := h (log l-max 0 m)
  let X := fun ω => starCount A (p ω)
  let Y := fun ω => starCount T (p ω)
  let W := fun ω => starCut A A (p ω)
  let Q := fun ω => upper τ (p ω).1
  have ha' : a ≤ 0.000001 :=
    (div_le_iff₀ (by linarith : 0 < C+1)).mpr (by linarith)
  have hθ₀ := (h_bounds (log l-max 0 m)).1
  have hθ' : θ ≤ 0.514 := by
    refine (logistic_le_of_le (sub_le_self _ (le_max_left _ _))).trans ?_
    rw [h,exp_log hl,div_le_iff₀ (by positivity)]
    linarith
  have hθ₁ : θ ≤ 1 := hθ'.trans (by norm_num)
  have hA (z : ℝ) : 0 ≤ A z ∧ A z ≤ 1 := by unfold A tailIndicator; split <;> norm_num
  have hT (z : ℝ) : 0 ≤ T z ∧ T z ≤ 1 := by unfold T tailIndicator; split <;> norm_num
  have hmA : Measurable A := measurable_const.ite
    (measurableSet_lt measurable_const measurable_id) measurable_const
  have hmT : Measurable T := measurable_const.ite
    ((measurableSet_lt measurable_const measurable_id).inter
      (measurableSet_le measurable_id measurable_const)) measurable_const
  have hmW : Measurable W := (hmA.comp hp.fst).mul
    (Finset.measurable_sum _ fun j _ => hmA.comp ((measurable_pi_apply j).comp hp.snd))
  have hmQ : Measurable Q := hp.fst.ite (measurableSet_lt measurable_const hp.fst) measurable_const
  have hrow : Measurable (fun ω => ∑ j, lower τ ((p ω).2 j)) := by
    apply Finset.measurable_sum
    intro j _
    have h := (measurable_pi_apply j).comp hp.snd
    exact measurable_const.ite (measurableSet_lt measurable_const h) h
  have hmE : Measurable E := measurable_const.ite
    ((measurableSet_lt measurable_const hp.fst).inter
      (measurableSet_lt hrow ((measurable_const.sub hp.fst).mul_const m))) measurable_const
  have hW (ω : Ω) : 0 ≤ W ω ∧ W ω ≤ d := by
    have hn : 0 ≤ ∑ j, A ((p ω).2 j) := sum_nonneg fun j _ => (hA _).1
    refine ⟨mul_nonneg (hA _).1 hn, (mul_le_of_le_one_left hn (hA _).2).trans ?_⟩
    simpa using sum_le_sum (s:=univ) (fun j (_ : j ∈ univ) => (hA ((p ω).2 j)).2)
  have box {f : Ω → ℝ} {b : ℝ} (hf : Measurable f)
      (hb : ∀ᵐ ω ∂ν, 0 ≤ f ω ∧ f ω ≤ b) : Integrable f ν := by
    apply (integrable_const b).mono' hf.aestronglyMeasurable
    exact hb.mono fun _ hw => by simpa [Real.norm_eq_abs,abs_of_nonneg hw.1] using hw.2
  have hiX : Integrable X ν := box (hmA.comp hp.fst) (Eventually.of_forall fun ω => hA (p ω).1)
  have hiY : Integrable Y ν := box (hmT.comp hp.fst) (Eventually.of_forall fun ω => hT (p ω).1)
  have hiW := box hmW (Eventually.of_forall hW)
  have hiE := box hmE (b:=1) (Eventually.of_forall fun ω => by unfold E; split <;> norm_num)
  have hiQ := box hmQ (b:=1) (by
    filter_upwards [ha] with ω hw
    have hq := hw.equation hl
    have hθ : l/(1+l) ≤ 1 := (div_le_iff₀ (by positivity)).mpr (by linarith)
    unfold Q upper
    split
    · exact ⟨hq.1.le,hq.2.1.trans hθ⟩
    · norm_num)
  have hlocal : ∀ᵐ ω ∂ν, W ω ≤ K*X ω ∧
      Q ω ≤ θ*X ω-(a^2/3)*W ω+2*a*Y ω+E ω := by
    filter_upwards [ha] with ω hw
    by_cases hS : α < (p ω).1
    · have hh := hw.shifted_tail_site (m:=m) hl hl' hC hτα hα hS
      have hx : X ω = 1 := by simp [X,starCount,A,tailIndicator,hS]
      have hy : Y ω = 0 := by simp [Y,starCount,T,tailIndicator,not_le.mpr hS]
      have hw' : W ω = ∑ j, A ((p ω).2 j) := by simp [W,starCut,A,tailIndicator,hS]
      have hH : τ < (p ω).1 := hτα.trans_lt hS
      rw [hx,hy,hw',show Q ω = (p ω).1 from if_pos hH,mul_one,mul_zero,add_zero]
      refine ⟨hh.1,?_⟩
      by_cases hbad : (∑ j, lower τ ((p ω).2 j)) < (1-(p ω).1)*m
      · rw [show E ω = 1 by simp [E,hH,hbad]]
        have hbase := (h_bounds (log l)).2
        linarith only [hh.2.1,hbase,hθ₀]
      · rw [show E ω = 0 by simp [E,hbad],add_zero]
        have hgood := (hh.2.2 (le_of_not_gt hbad)).2
        linarith only [hgood]
    · have hx : X ω = 0 := by simp [X,starCount,A,tailIndicator,hS]
      have hw' : W ω = 0 := by simp [W,starCut,A,tailIndicator,hS]
      rw [hx,hw',mul_zero,mul_zero,mul_zero,sub_zero,zero_add]
      refine ⟨le_rfl,?_⟩
      by_cases hH : τ < (p ω).1
      · have hy : Y ω = 1 := by simp [Y,starCount,T,tailIndicator,hH,le_of_not_gt hS]
        rw [hy,mul_one,show Q ω = (p ω).1 from if_pos hH]
        exact (le_of_not_gt hS).trans (hα'.trans (le_add_of_nonneg_right (by
          unfold E
          split <;> norm_num)))
      · simp [Q,upper,Y,starCount,T,tailIndicator,E,hH]
  have ht : 0 ≤ t := div_nonneg (mul_nonneg rdy.hp.le (integral_nonneg fun ω => (hW ω).1)) (by norm_num)
  have hr : 0 ≤ r := mul_nonneg rdy.hp.le (integral_nonneg fun ω => (hA _).1)
  have hu : 0 ≤ u := mul_nonneg rdy.hp.le (integral_nonneg fun ω => (hT _).1)
  have ht' : t ≤ K*r/2 := by
    have hh := integral_mono_ae hiW (hiX.const_mul K) (hlocal.mono fun _ he => he.1)
    change (∫ ω, W ω ∂ν) ≤ ∫ ω, K*X ω ∂ν at hh
    rw [integral_const_mul] at hh
    exact (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hh rdy.hp.le) (by norm_num)).trans_eq
      (by change (d:ℝ)*(K*∫ ω, X ω ∂ν)/2 = K*((d:ℝ)*∫ ω, X ω ∂ν)/2; ring)
  have hbudget : B ≤ θ*r-(2/3)*a^2*t+2*a*u+2*y d β := by
    have hsub : Integrable (fun ω => θ*X ω-(a^2/3)*W ω) ν :=
      (hiX.const_mul θ).sub (hiW.const_mul (a^2/3))
    have hadd : Integrable (fun ω => θ*X ω-(a^2/3)*W ω+2*a*Y ω) ν :=
      hsub.add (hiY.const_mul (2*a))
    have hh := integral_mono_ae hiQ (hadd.add hiE) (hlocal.mono fun _ he => he.2)
    change (∫ ω, Q ω ∂ν) ≤ ∫ ω, θ*X ω-(a^2/3)*W ω+2*a*Y ω+E ω ∂ν at hh
    rw [integral_add hadd hiE,integral_add hsub (hiY.const_mul (2*a)),
      integral_sub (hiX.const_mul θ) (hiW.const_mul (a^2/3)),
      integral_const_mul,integral_const_mul,integral_const_mul] at hh
    change (d:ℝ)*(∫ ω, E ω ∂ν) ≤ 2*y d β at hE
    change (d:ℝ)*(∫ ω, Q ω ∂ν) ≤
      θ*((d:ℝ)*∫ ω, X ω ∂ν)-(2/3)*a^2*(((d:ℝ)*∫ ω, W ω ∂ν)/2)+
      2*a*((d:ℝ)*∫ ω, Y ω ∂ν)+2*y d β
    linarith only [mul_le_mul_of_nonneg_left hh rdy.hp.le,hE]
  have hk : 0 < jointKappa C := (jointKappa_range hC).1
  have hpow : power d (-jointKappa C/3) ≤ 1 :=
    rpow_le_one_of_one_le_of_nonpos rdy.one (by linarith)
  have hβ : 0 < β := rdy.pos
  have hy : y d β ≤ 1 := rpow_le_one_of_one_le_of_nonpos rdy.one (by linarith)
  have hkt : 2*jointKappa C*t ≤ 0.001*r := by
    linarith only [mul_le_mul_of_nonneg_left ht' (by positivity : 0 ≤ 2*jointKappa C),
      mul_le_mul_of_nonneg_right (joint_degree_budget hC) hr]
  obtain ⟨_,hscale,_⟩ := scale_sandwich rdy.hd rdy.logbig hs
  have hr' : r ≤ 2.01*L d := by linarith only [hj,hkt,hpow,hscale,hr,hu,rdy.logbig]
  have hu' : u ≤ 10*L d := by linarith only [hj,hkt,hpow,hscale,hr,hu,rdy.logbig,hr']
  have hBu : B ≤ θ*r+0.00002*L d+2*y d β := by
    linarith only [hbudget,(show 0 ≤ (2/3)*a^2*t by positivity),
      mul_le_mul_of_nonneg_left hu' (show 0 ≤ 2*a by unfold a jointSmall; positivity),
      mul_le_mul_of_nonneg_right ha' (show 0 ≤ 20*L d by linarith [rdy.logbig])]
  have hrlow : 1.9*L d ≤ r := by
    linarith only [hB,hBu,mul_le_mul_of_nonneg_right hθ' hr,hy,rdy.logbig]
  have hθlow : 0.48 < θ := by
    apply lt_of_not_ge
    intro hh
    linarith only [hB,hBu,mul_le_mul_of_nonneg_right hh hr,hr',hy,rdy.logbig]
  have hθshift : θ ≤ h (log l-m) := logistic_le_of_le (sub_le_sub_left (le_max_right _ _) _)
  have hprof := (joint_profile_upper hC rdy.hd rdy.logbig hs hrlow ht hu ht' hj
    hθlow.le hθ₁ (show B-2*y d β ≤ _ from by linarith only [hbudget])).2
  exact ⟨hθlow.trans_le hθshift,
    by linarith only [hbudget,mul_le_mul_of_nonneg_right hθshift hr],
    hθlow.le,by linarith only [hprof]⟩
end
end Transition.Band

#print axioms Transition.Band.Aligned.shifted_tail_site
#print axioms Transition.Band.tail_shifted_mass



