import Transition.GeometryVacancyFieldTailSizeBound
import Transition.GeometrySite

namespace Transition.Band
noncomputable section
open Classical Filter Finset MeasureTheory Real P8Hardcore
open scoped Topology

private theorem tail_site_logistic {l p : ℝ} (hl : 0 < l) (hp : 0 < p) (hu : p < 1) :
    h (log l - Field.z l p) = p := by
  have hq : 0 < 1-p := sub_pos.mpr hu
  have he : exp (log l-Field.z l p) = p/(1-p) := by
    rw [exp_sub,exp_log hl,Field.z,exp_log (by positivity)]
    field_simp [hl.ne',hq.ne',hp.ne']
    ring
  rw [h,he]
  field_simp [hq.ne']

variable {Ω : Type} [MeasurableSpace Ω] {ν : Measure Ω} [IsProbabilityMeasure ν]
  {d : ℕ} {x : Ω → Star d} {C l τ α s : ℝ}

/-- The pointwise penalty and size consequences of the actual joint-count
inequality. Large and moderate sets partition the high set on this field. -/
theorem tail_support_of_joint (hx : Measurable x) (ha : ∀ᵐ ω ∂ν, Aligned l (x ω))
    (hC : 1 ≤ C) (hd : 0 < d) (hL : 100000000 ≤ L d) (hs : Scale d s)
    (hl : 0 < l) (hl' : l ≤ 1.05) (hα : jointSmall C ≤ α) (hα' : α ≤ 2*jointSmall C)
    (hτα : τ ≤ α) :
    let A := tailIndicator (fun z => α < z)
    let T := tailIndicator (fun z => τ < z ∧ z ≤ α)
    let r := (d:ℝ)*(∫ ω, starCount A (x ω) ∂ν)
    let u := (d:ℝ)*(∫ ω, starCount T (x ω) ∂ν)
    let t := (d:ℝ)*(∫ ω, starCut A A (x ω) ∂ν)/2
    let B := (d:ℝ)*(∫ ω, upper τ (x ω).1 ∂ν)
    r+u/2 ≤ s+2*jointKappa C*t+power d (-jointKappa C/3) →
    0.985*L d ≤ B →
    (d:ℝ)*(∫ ω, if τ < (x ω).1 then 1 else 0 ∂ν) < 10*L d ∧
      0.48 ≤ h (log l) ∧ B ≤ h (log l)*s+power d (-jointKappa C/3) := by
  intro A T r u t B hj hB
  let a := jointSmall C
  let K : ℝ := jointDegree C
  let θ := h (log l)
  let κ := jointKappa C
  let X := fun ω => starCount A (x ω)
  let Y := fun ω => starCount T (x ω)
  let W := fun ω => starCut A A (x ω)
  let Q := fun ω => upper τ (x ω).1
  have ha₀ : 0 < a := by unfold a jointSmall; positivity
  have ha' : a ≤ 0.000001 := (div_le_iff₀ (by linarith : 0 < C+1)).mpr (by linarith)
  have hhθ : θ = l/(1+l) := by simp [θ,h,exp_log hl]
  have hθ₀ : 0 < θ := by rw [hhθ]; positivity
  have hθ' : θ ≤ 0.514 := by rw [hhθ,div_le_iff₀ (by positivity)]; linarith
  have hθ₁ : θ ≤ 1 := hθ'.trans (by norm_num)
  have hconst : exp (log l) ≤ 1.05 := by rwa [exp_log hl]
  have hA (z : ℝ) : 0 ≤ A z ∧ A z ≤ 1 := by unfold A tailIndicator; split <;> norm_num
  have hT (z : ℝ) : 0 ≤ T z ∧ T z ≤ 1 := by unfold T tailIndicator; split <;> norm_num
  have hmA : Measurable A := measurable_const.ite
    (measurableSet_lt measurable_const measurable_id) measurable_const
  have hmT : Measurable T := measurable_const.ite
    ((measurableSet_lt measurable_const measurable_id).inter
      (measurableSet_le measurable_id measurable_const)) measurable_const
  have hmW : Measurable W := (hmA.comp hx.fst).mul
    (Finset.measurable_sum _ fun j _ => hmA.comp ((measurable_pi_apply j).comp hx.snd))
  have hmQ : Measurable Q := hx.fst.ite (measurableSet_lt measurable_const hx.fst) measurable_const
  have hX (ω : Ω) : 0 ≤ X ω ∧ X ω ≤ 1 := hA _
  have hY (ω : Ω) : 0 ≤ Y ω ∧ Y ω ≤ 1 := hT _
  have hW (ω : Ω) : 0 ≤ W ω ∧ W ω ≤ d := by
    have hn : 0 ≤ ∑ j, A ((x ω).2 j) := sum_nonneg fun j _ => (hA _).1
    refine ⟨mul_nonneg (hX ω).1 hn, (mul_le_of_le_one_left hn (hX ω).2).trans ?_⟩
    simpa only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one] using
      (sum_le_sum (s:=univ) (fun j (_ : j ∈ univ) => (hA ((x ω).2 j)).2))
  have integrable_box {f : Ω → ℝ} {K : ℝ} (hf : Measurable f)
      (hK : ∀ᵐ ω ∂ν, 0 ≤ f ω ∧ f ω ≤ K) : Integrable f ν := by
    apply (integrable_const K).mono' hf.aestronglyMeasurable
    exact hK.mono fun _ hw => by simpa [Real.norm_eq_abs,abs_of_nonneg hw.1] using hw.2
  have hiX : Integrable X ν := integrable_box (hmA.comp hx.fst) (Eventually.of_forall hX)
  have hiY : Integrable Y ν := integrable_box (hmT.comp hx.fst) (Eventually.of_forall hY)
  have hiW := integrable_box hmW (Eventually.of_forall hW)
  have hiQ := integrable_box hmQ (K:=1) (by
    filter_upwards [ha] with ω hw
    have hq := hw.equation hl
    have hθq : (x ω).1 ≤ θ := by rw [hhθ]; exact hq.2.1
    have hy : (x ω).1 ≤ 1 := hθq.trans hθ₁
    unfold Q upper
    split
    · exact ⟨hq.1.le,hy⟩
    · norm_num)
  have hd' : 0 < (d:ℝ) := Nat.cast_pos.mpr hd
  have hr : 0 ≤ r := mul_nonneg hd'.le (integral_nonneg fun ω => (hX ω).1)
  have hu : 0 ≤ u := mul_nonneg hd'.le (integral_nonneg fun ω => (hY ω).1)
  have ht : 0 ≤ t := div_nonneg (mul_nonneg hd'.le (integral_nonneg fun ω => (hW ω).1)) (by norm_num)
  have hlocal : ∀ᵐ ω ∂ν, W ω ≤ K*X ω ∧
      Q ω ≤ θ*X ω-(a^2/3)*W ω+2*a*Y ω := by
    filter_upwards [ha] with ω hw
    by_cases hx' : α < (x ω).1
    · let k := ∑ j, A ((x ω).2 j)
      have hk : 0 ≤ k := sum_nonneg fun j _ => (hA _).1
      have hq := hw.equation hl
      have hp' : (x ω).1 < 1 := hq.2.1.trans_lt (by rw [← hhθ]; linarith)
      have hz : a*k ≤ Field.z l (x ω).1 := by
        rw [hq.2.2.2,mul_sum]
        apply sum_le_sum
        intro j _
        have hb := Field.phi_lower hq.1.le (hq.2.2.1 j).1.le (hq.2.2.1 j).2.2
        by_cases hh : α < (x ω).2 j
        · simpa [A,tailIndicator,hh] using (hα.trans hh.le).trans hb
        · simpa [A,tailIndicator,hh] using (hq.2.2.1 j).1.le.trans hb
      have he := tail_site_logistic hl hq.1 hp'
      have hsite := joint_site_loss hC hconst hk hz (he.symm ▸ (hα.trans hx'.le))
      have hX₁ : X ω = 1 := by simp [X,starCount,A,tailIndicator,hx']
      have hY₀ : Y ω = 0 := by simp [Y,starCount,T,tailIndicator,not_le.mpr hx']
      have hW₁ : W ω = k := by simp [W,starCut,A,tailIndicator,hx',k]
      have hQ₁ : Q ω = (x ω).1 := if_pos (hτα.trans_lt hx')
      rw [hX₁,hY₀,hW₁,hQ₁,mul_one,mul_zero,add_zero]
      exact ⟨hsite.1,by rw [he] at hsite; linarith only [hsite.2]⟩
    · have hX₀ : X ω = 0 := by simp [X,starCount,A,tailIndicator,hx']
      have hW₀ : W ω = 0 := by simp [W,starCut,A,tailIndicator,hx']
      rw [hX₀,hW₀,mul_zero,mul_zero,mul_zero,sub_zero,zero_add]
      refine ⟨le_rfl,?_⟩
      by_cases hy' : τ < (x ω).1
      · have hy₁ : Y ω = 1 := by simp [Y,starCount,T,tailIndicator,hy',le_of_not_gt hx']
        rw [hy₁,mul_one,show Q ω = (x ω).1 from if_pos hy']
        exact (le_of_not_gt hx').trans hα'
      · simp [Q,upper,Y,starCount,T,tailIndicator,hy']
  have ht' : t ≤ K*r/2 := by
    have hh := integral_mono_ae hiW (hiX.const_mul K) (hlocal.mono fun _ he => he.1)
    change (∫ ω, W ω ∂ν) ≤ ∫ ω, K*X ω ∂ν at hh
    rw [integral_const_mul] at hh
    exact (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hh hd'.le) (by norm_num)).trans_eq
      (by change (d:ℝ)*(K*∫ ω, X ω ∂ν)/2 = K*((d:ℝ)*∫ ω, X ω ∂ν)/2; ring)
  have hbudget : B ≤ θ*r-(2/3)*a^2*t+2*a*u := by
    have hf := ((hiX.const_mul θ).sub (hiW.const_mul (a^2/3))).add (hiY.const_mul (2*a))
    have hh := integral_mono_ae hiQ hf (hlocal.mono fun _ he => he.2)
    change (∫ ω, Q ω ∂ν) ≤ ∫ ω, θ*X ω-(a^2/3)*W ω+2*a*Y ω ∂ν at hh
    have hsub : Integrable (fun ω => θ*X ω-(a^2/3)*W ω) ν :=
      (hiX.const_mul θ).sub (hiW.const_mul (a^2/3))
    rw [integral_add hsub (hiY.const_mul (2*a)),
      integral_sub (hiX.const_mul θ) (hiW.const_mul (a^2/3)),
      integral_const_mul,integral_const_mul,integral_const_mul] at hh
    exact (mul_le_mul_of_nonneg_left hh hd'.le).trans_eq (by
      change (d:ℝ)*(θ*(∫ ω, X ω ∂ν)-(a^2/3)*(∫ ω, W ω ∂ν)+2*a*(∫ ω, Y ω ∂ν)) =
        θ*((d:ℝ)*(∫ ω, X ω ∂ν))-(2/3)*a^2*((d:ℝ)*(∫ ω, W ω ∂ν)/2)+
          2*a*((d:ℝ)*(∫ ω, Y ω ∂ν))
      ring)
  have hk : 0 < κ := (jointKappa_range hC).1
  have hpow : power d (-κ/3) ≤ 1 :=
    rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast hd : (1:ℝ) ≤ d) (by linarith)
  have hkt : 2*κ*t ≤ 0.001*r := by
    have hh := mul_le_mul_of_nonneg_left ht' (by positivity : 0 ≤ 2*κ)
    have he := mul_le_mul_of_nonneg_right (joint_degree_budget hC) hr
    linarith only [hh,he]
  obtain ⟨_,hscale,_⟩ := scale_sandwich hd hL hs
  have hr' : r ≤ 2.01*L d := by linarith only [hj,hkt,hpow,hscale,hr,hu,hL]
  have hu' : u ≤ 10*L d := by linarith only [hj,hkt,hpow,hscale,hr,hu,hL,hr']
  have hloss : 0 ≤ (2/3)*a^2*t := by positivity
  have hBu : B ≤ θ*r+0.00002*L d := by
    have hh := mul_le_mul_of_nonneg_left hu' (by positivity : 0 ≤ 2*a)
    have he := mul_le_mul_of_nonneg_right ha' (show 0 ≤ 20*L d by linarith)
    linarith only [hbudget,hloss,hh,he]
  have hrlow : 1.9*L d ≤ r := by
    linarith only [hB,hBu,mul_le_mul_of_nonneg_right hθ' hr,hL]
  have hθlow : 0.48 ≤ θ := by
    apply le_of_not_gt
    intro hh
    linarith only [hB,hBu,mul_le_mul_of_nonneg_right hh.le hr,hr',hL]
  obtain ⟨hsize,hbound⟩ := joint_profile_upper hC hd hL hs hrlow ht hu ht' hj hθlow hθ₁ hbudget
  have hsum : (d:ℝ)*(∫ ω, if τ < (x ω).1 then (1:ℝ) else 0 ∂ν) = r+u := by
    change (d:ℝ)*(∫ ω, if τ < (x ω).1 then (1:ℝ) else 0 ∂ν) =
      (d:ℝ)*(∫ ω, X ω ∂ν)+(d:ℝ)*(∫ ω, Y ω ∂ν)
    rw [← mul_add,← integral_add hiX hiY]
    congr 1
    apply integral_congr_ae
    apply Eventually.of_forall
    intro ω
    by_cases hx' : α < (x ω).1
    · simp [X,Y,starCount,A,T,tailIndicator,hx',hτα.trans_lt hx',not_le.mpr hx']
    · simp [X,Y,starCount,A,T,tailIndicator,hx',le_of_not_gt hx']
  exact ⟨hsum.trans_lt hsize,hθlow,hbound⟩

variable {V : Type} {N : V → Fin d → V} {v : V}
  {μ : Measure (V → Bool)} [IsProbabilityMeasure μ]
  {n : ℕ → ℕ} {G : ∀ k, Graph (n k)} {σ : ∀ k, Fin (n k) → Bool}
  {c : ∀ k, RandomCover N v (G k) (σ k)}

/-- Discharge the finite-to-tail joint premises and the numerical threshold
separation at the paper's prescribed windows. -/
theorem CoverLimit.tail_high_support (hc : CoverLimit N v c μ id)
    (rev : ∀ w j, ∃ k, N (N w j) k = w)
    (hpos : ∀ᶠ k in atTop, 0 < n k) (hC : 1 ≤ C)
    (r : Vacancy.Ready d (jointSmall C/10000)) (hL : 2000/jointSmall C ≤ L d)
    (hl : 0 < l) (hl' : l ≤ 1.05) (hs : Scale d s)
    (hα : jointSmall C ≤ α) (hα' : α ≤ 2*jointSmall C)
    (hτ : power d (-(jointSmall C/10000))/2 ≤ τ)
    (hτ' : τ ≤ power d (-(jointSmall C/10000)))
    (hjoint : ∀ᶠ k in atTop, JointProperty d (jointKappa C) (n k) (G k))
    (hweight : ∀ᶠ k in atTop, JointWeightedLower C d (G k))
    (hfinite : ∀ᶠ k in atTop, ∀ S : Finset (Fin (n k)),
       (∀ i ∈ S, ∑ j ∈ S, adjacencyEntry (G k) i j ≤ (jointDegree C:ℝ)) →
       S.card ≤ 2.01*(n k:ℝ)*L d/d)
    {R : ℕ → ℕ} {x : (V → Bool) → Star d} (hx : Measurable x)
    (hlim : ∀ᵐ ω ∂μ, Tendsto (fun k => msgStar N v ω l (R k)) atTop (𝓝 (x ω)))
    (ha : ∀ᵐ ω ∂μ, Aligned l (x ω))
    (hno : ∀ᵐ ω ∂μ, ∀ i : Option (Fin d), coord (x ω) i ≠ α ∧ coord (x ω) i ≠ τ) :
    let B := (d:ℝ)*(∫ ω, upper τ (x ω).1 ∂μ)
    0.985*L d ≤ B →
    (d:ℝ)*(∫ ω, if τ < (x ω).1 then 1 else 0 ∂μ) < 10*L d ∧
      0.48 ≤ h (log l) ∧ B ≤ h (log l)*s+power d (-jointKappa C/3) := by
  intro B hB
  have ha₀ : 0 < jointSmall C := by unfold jointSmall; positivity
  have hLa : 2000 ≤ L d*jointSmall C := (div_le_iff₀ ha₀).mp hL
  have hD : power d (-(jointSmall C/10000)) ≤ jointSmall C := by
    let β := jointSmall C/10000
    change power d (-β) ≤ jointSmall C
    have hp : 0 < power d β := rpow_pos_of_pos r.hp _
    have hLp : 0 < L d := by linarith [r.hL]
    have hh : L d ≤ power d β := by
      have hm : 100000*L d^2 < power d β := r.margin
      nlinarith [r.hL,sq_nonneg (L d-1)]
    have he : power d (-β) = (power d β)⁻¹ := by rw [power,power,rpow_neg r.hp.le]
    rw [he, inv_le_comm₀ hp ha₀]
    exact ((inv_le_iff_one_le_mul₀ ha₀).mpr (by linarith only [hLa])).trans hh
  have hτα : τ ≤ α := hτ'.trans (hD.trans hα)
  have hj := hc.tail_joint_of_high_mass rev hpos r.hd hC hL hl hl' hα hα' hτ hs
    hjoint hweight hfinite hx hlim ha hno hB
  exact tail_support_of_joint hx ha hC r.hd r.logbig hs hl hl' hα hα' hτα hj hB

end
end Transition.Band

#print axioms Transition.Band.tail_support_of_joint
#print axioms Transition.Band.CoverLimit.tail_high_support
