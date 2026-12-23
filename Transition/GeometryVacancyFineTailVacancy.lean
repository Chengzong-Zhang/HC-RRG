import Transition.GeometryVacancyFineTailCut
import Transition.GeometryVacancyFineNearTailBands

namespace Transition.Band
noncomputable section
open Classical Filter Finset MeasureTheory P8Hardcore Real Vacancy
open scoped Topology

variable {d : ℕ} {Ω : Type} [MeasurableSpace Ω] {ν : Measure Ω}
  {n : ℕ → ℕ} {G : ∀ k, Graph (n k)} {p : ∀ k, Fin (n k) → ℝ}
  {τ : ℝ} {x : Ω → Star d}

set_option maxHeartbeats 400000 in
open Field.Fine Field.Fine.Refined in
/-- The fine vacancy mean and second moment on the same star as the
occupation cutoff. The graph estimates are applied with the empty
test set, with slack in the high-set size and mass limits. -/
theorem tail_fine_vacancy_moments (h : Approx G p τ (ν.map x)) (hx : Measurable x)
    (q : Degree d) (hτ : 0 < τ)
    (hpos : ∀ᶠ k in atTop, 0 < n k) (hclaim : ∀ᶠ k in atTop, Hit.Claim d (n k) (G k))
    (hp : ∀ k i, 0 ≤ p k i ∧ p k i ≤ 0.5002) :
    let S := (d:ℝ)*∫ ω, (if τ < (x ω).1 then (1:ℝ) else 0) ∂ν
    let B := (d:ℝ)*∫ ω, upper τ (x ω).1 ∂ν
    let V := fun ω => min (treeRow τ (x ω)).2.2.2.2 (Hit.M₀ d)
    S ≤ L d^4 → L d-0.1 ≤ B → B ≤ L d+2*log (L d) →
    |(d:ℝ)*(∫ ω, V ω ∂ν)-d*exp (-B)| ≤ power d (-0.243) ∧
    (d:ℝ)*∫ ω, (V ω)^2 ∂ν ≤ power d (-0.492) := by
  intro S B V hS hB hB'
  let H (k : ℕ) := level τ (p k)
  let w (k : ℕ) := upper τ ∘ p k
  have hrow (f : Row → ℝ) (hf : Continuous f) :
      Tendsto (fun k => (d:ℝ)*rateAvg (f ∘ graphRow (G k) τ (p k))) atTop
        (𝓝 ((d:ℝ)*∫ ω, f (treeRow τ (x ω)) ∂ν)) := by
    have h₀ := h f hf
    rw [integral_map (f:=fun z => f (treeRow τ z)) hx.aemeasurable
      (hf.measurable.comp (treeRow_measurable τ)).aestronglyMeasurable] at h₀
    exact h₀.const_mul _
  have hb : Tendsto (fun k => Vacancy.mass d (w k)) atTop (𝓝 B) := by
    apply (hrow Prod.fst continuous_fst).congr
    intro k
    change (d:ℝ)*rateAvg (w k) = _
    unfold rateAvg Vacancy.mass
    ring
  have hs : Tendsto (fun k => (d:ℝ)*((H k).card:ℝ)/n k) atTop (𝓝 S) := by
    let f : Row → ℝ := fun z => min 1 (z.1/τ)
    have he (z : ℝ) : min 1 (upper τ z/τ) = if τ < z then (1:ℝ) else 0 := by
      by_cases hz : τ < z
      · have ht : 1 ≤ z/τ := (le_div_iff₀ hτ).mpr (by simpa using hz.le)
        simp [upper,hz,min_eq_left ht]
      · simp [upper,hz]
    have hh := hrow f (continuous_const.min (continuous_fst.div_const τ))
    change Tendsto _ atTop (𝓝 ((d:ℝ)*∫ ω, min 1 (upper τ (x ω).1/τ) ∂ν)) at hh
    simp_rw [he] at hh
    apply hh.congr
    intro k
    unfold rateAvg
    rw [← mul_div_assoc]
    apply congrArg (fun z : ℝ => (d:ℝ)*z/n k)
    change (∑ i : Fin (n k), min 1 (upper τ (p k i)/τ)) = _
    simp only [he,sum_boole,H,level]
  have hmean := hrow (fun z => min z.2.2.2.2 (Hit.M₀ d))
    (continuous_snd.snd.snd.snd.min continuous_const)
  have hquad := hrow (fun z => (min z.2.2.2.2 (Hit.M₀ d))^2)
    ((continuous_snd.snd.snd.snd.min continuous_const).pow 2)
  have hL : 0 < L d := by linarith [q.hl]
  have hSm : S < 2*L d^4 := hS.trans_lt (by nlinarith only [pow_pos hL 4])
  have hBlo : 0.9999992*L d < B := by linarith [q.hL]
  have hBhi : B < 3*L d := by linarith only [hB',q.loghi,q.hL]
  have htests : ∀ᶠ k in atTop, Hit.Scores d (G k) (H k) ∅ (w k) := by
    filter_upwards [hclaim,hpos,hs.eventually (gt_mem_nhds hSm),
      hb.eventually (lt_mem_nhds hBlo),hb.eventually (gt_mem_nhds hBhi)]
      with k hk hn hsize hlow hhigh
    have hs' : ((H k).card:ℝ) ≤ 2*Transition.N (n k) d*L d^4 := by
      have hprod := (div_le_iff₀ (Nat.cast_pos.mpr hn)).mp hsize.le
      unfold Transition.N
      rw [show 2*((n k:ℝ)/d)*L d^4 = ((2*L d^4)*(n k:ℝ))/(d:ℝ) by ring]
      exact (le_div_iff₀ q.hp).mpr (by simpa only [mul_comm ((H k).card:ℝ)] using hprod)
    have hzero : (d:ℝ)*((∅ : Finset (Fin (n k))).card:ℝ) ≤ 3*L d*(n k:ℝ) := by
      rw [card_empty,Nat.cast_zero,mul_zero]
      exact mul_nonneg (mul_nonneg (by norm_num) hL.le) (Nat.cast_nonneg _)
    have hw (i : Fin (n k)) : 0 ≤ w k i ∧ w k i ≤ 0.5002 := by
      change 0 ≤ upper τ (p k i) ∧ upper τ (p k i) ≤ 0.5002
      unfold upper
      split
      · exact hp k i
      · norm_num
    have hsupp (i : Fin (n k)) (hi : i ∉ H k) : w k i = 0 := by
      have hnot : ¬ τ < p k i := fun hi' => hi (mem_filter.mpr ⟨mem_univ _,hi'⟩)
      simp [w,upper,hnot]
    exact hk.2 (H k) ∅ (w k) hs' (empty_subset _) hzero hw hsupp hlow.le hhigh.le
  have hmean' : Tendsto (fun k => (d:ℝ)*rateAvg (Hit.R d (G k) (H k) (w k)))
      atTop (𝓝 ((d:ℝ)*∫ ω, V ω ∂ν)) := hmean.congr (fun _ => rfl)
  have hquad' : Tendsto (fun k => (d:ℝ)*rateAvg (fun i => (Hit.R d (G k) (H k) (w k) i)^2))
      atTop (𝓝 ((d:ℝ)*∫ ω, (V ω)^2 ∂ν)) := hquad.congr (fun _ => rfl)
  have hfirst : ∀ᶠ k in atTop,
      |(d:ℝ)*rateAvg (Hit.R d (G k) (H k) (w k)) -
        d*exp (-Vacancy.mass d (w k))| ≤ power d (-0.243) :=
    htests.mono fun _ hh => hh.1
  have hsecond : ∀ᶠ k in atTop,
      (d:ℝ)*rateAvg (fun i => (Hit.R d (G k) (H k) (w k) i)^2) ≤ power d (-0.492) :=
    htests.mono fun _ hh => hh.2.1
  have hExp : Tendsto (fun k => (d:ℝ)*Real.exp (-Vacancy.mass d (w k))) atTop
      (𝓝 ((d:ℝ)*Real.exp (-B))) := ((continuous_exp.tendsto (-B)).comp hb.neg).const_mul _
  exact ⟨le_of_tendsto ((hmean'.sub hExp).abs) hfirst,
    le_of_tendsto hquad' hsecond⟩

variable {V : Type} {N : V → Fin d → V} {v : V} {μ : Measure (V → Bool)}
  [IsProbabilityMeasure μ] {σ : ∀ k, Fin (n k) → Bool}
  {c : ∀ k, RandomCover N v (G k) (σ k)}

open Field.Fine Field.Fine.Refined in
theorem CoverLimit.tail_fine_vacancy (h : CoverLimit N v c μ id)
    (rev : ∀ w j, ∃ k, N (N w j) k = w)
    {l : ℝ} (q : Degree d) (hl : 0 ≤ l) (hθ : l/(1+l) ≤ 0.5002) (hτ : 0 < τ)
    (u : V → (V → Bool) → ℝ) (R : ℕ → ℕ) (hp : ∀ w, TailPosterior N μ w (u w))
    (hlim : ∀ᵐ ω ∂μ, Tendsto (fun k => msgStar N v ω l (R k)) atTop
      (𝓝 (u v ω, fun j => u (N v j) ω)))
    (hno : ∀ᵐ ω ∂μ, Nonatom τ (u v ω, fun j => u (N v j) ω))
    (hpos : ∀ᶠ k in atTop, 0 < n k) (hclaim : ∀ᶠ k in atTop, Hit.Claim d (n k) (G k)) :
    let S := (d:ℝ)*∫ ω, (if τ < u v ω then (1:ℝ) else 0) ∂μ
    let B := (d:ℝ)*∫ ω, upper τ (u v ω) ∂μ
    let V := lowExteriorWeight N v u τ (Hit.M₀ d)
    S ≤ L d^4 → L d-0.1 ≤ B → B ≤ L d+2*log (L d) →
    |(d:ℝ)*(∫ ω, V ω ∂μ)-d*exp (-B)| ≤ power d (-0.243) ∧
    (d:ℝ)*∫ ω, (V ω)^2 ∂μ ≤ power d (-0.492) := by
  intro S B r hS hB hB'
  let x : (V → Bool) → Star d := fun ω => (u v ω, fun j => u (N v j) ω)
  have hu (w : V) : Measurable (u w) := ((hp w).1 0).mono (outside_sub _) le_rfl
  have hx : Measurable x := (hu v).prodMk (measurable_pi_lambda _ fun j => hu (N v j))
  have hmap : ∀ᵐ y ∂μ.map x, Nonatom τ y := by
    apply (ae_map_iff hx.aemeasurable ?_).mpr hno
    have he : {y : Star d | Nonatom τ y} =
        {y : Star d | y.1 ≠ τ} ∩ ⋂ j, {y : Star d | y.2 j ≠ τ} := by
      ext y
      simp [Nonatom]
    rw [he]
    exact (measurableSet_eq_fun measurable_fst measurable_const).compl.inter
      (MeasurableSet.iInter fun j =>
        (measurableSet_eq_fun ((measurable_pi_apply j).comp measurable_snd) measurable_const).compl)
  obtain ⟨φ,hφ,happ⟩ := h.approx rev hl R x hx hlim hmap
  have hweights (k : ℕ) (i : Fin (n (φ k))) :
      0 ≤ fieldMsg (G (φ k)) (σ (φ k)) l (R k) i ∧
        fieldMsg (G (φ k)) (σ (φ k)) l (R k) i ≤ 0.5002 := by
    obtain ⟨h₁,h₂⟩ := Field.msg_theta (G (φ k)) hl (σ (φ k)) (R k) i
    exact ⟨h₁,h₂.trans hθ⟩
  have hvac (ω : V → Bool) :
      min (treeRow τ (x ω)).2.2.2.2 (Hit.M₀ d) = r ω := by
    have ht : 0 ≤ Hit.M₀ d := rpow_nonneg q.hp.le _
    by_cases he : τ < u v ω
    · simp [r,treeRow,x,lowExteriorWeight,he,min_eq_left ht]
    · simp [r,treeRow,x,lowExteriorWeight,he,min_comm]
  have he := tail_fine_vacancy_moments happ hx q hτ (hφ.eventually hpos)
    (hφ.eventually hclaim) hweights hS hB hB'
  dsimp only at he
  simp_rw [hvac] at he
  exact he

open Field.Fine Field.Fine.Refined in
/-- The normalized fine exterior test is admissible, with the actual
tail mean as its denominator. -/
theorem normalized_fine_vacancy_admissible (q : Degree d)
    (r : (V → Bool) → ℝ) {B : ℝ} (hb : B ≤ L d+2*log (L d))
    (hr : ∀ᵐ ω ∂μ, 0 ≤ r ω ∧ r ω ≤ Hit.M₀ d)
    (hm : |(d:ℝ)*(∫ ω, r ω ∂μ)-d*exp (-B)| ≤ power d (-0.243))
    (hsq : (d:ℝ)*∫ ω, (r ω)^2 ∂μ ≤ power d (-0.492)) :
    let R := (d:ℝ)*∫ ω, r ω ∂μ
    1/2 ≤ L d^2*R ∧ 0 < R ∧
    (∀ᵐ ω ∂μ, 0 ≤ r ω/R ∧ r ω/R ≤ power d (-0.245)) ∧
    FineTailAdmissible d μ (fun ω => r ω/R) := by
  intro R
  have hL : 0 < L d := by linarith [q.hl]
  have h₀ := exp_le_exp.mpr (show 0 ≤ L d+2*log (L d)-B by linarith)
  rw [exp_zero,sub_eq_add_neg,exp_add,exp_add,two_mul,exp_add,exp_log hL,L,exp_log q.hp] at h₀
  have hmain : 1 ≤ L d^2*((d:ℝ)*exp (-B)) := by unfold L; linarith only [h₀]
  have hR : 1/2 ≤ L d^2*R := by
    change |R-(d:ℝ)*exp (-B)| ≤ _ at hm
    nlinarith only [hmain,mul_le_mul_of_nonneg_left (abs_le.mp hm).1 (sq_nonneg (L d)),
      q.decay (by decide : 2 ≤ 22) (by norm_num : (0.0001:ℝ) ≤ 0.243)]
  have hpos := pos_of_mul_pos_right ((half_pos one_pos).trans_le hR) (sq_nonneg _)
  have hinv : R⁻¹ ≤ 2*L d^2 := (inv_le_iff_one_le_mul₀ hpos).mpr (by linarith)
  have hcap : 2*L d^2*Hit.M₀ d ≤ power d (-0.245) := by
    exact q.absorb (by decide : 2 ≤ 22) (by norm_num : (2:ℝ) ≤ 1000000000)
      (by norm_num : (0.0001:ℝ) ≤ 0.247-0.245)
  have hRsq : (R⁻¹)^2 ≤ 4*L d^4 := by
    convert pow_le_pow_left₀ (inv_nonneg.mpr hpos.le) hinv 2 using 1 <;> ring
  have hs : 4*L d^4*power d (-0.492) ≤ power d (-0.489) := by
    exact q.absorb (by decide : 4 ≤ 22) (by norm_num : (4:ℝ) ≤ 1000000000)
      (by norm_num : (0.0001:ℝ) ≤ 0.492-0.489)
  refine ⟨hR,hpos,?_,?_,?_⟩
  · filter_upwards [hr] with ω hw
    refine ⟨div_nonneg hw.1 hpos.le,?_⟩
    rw [div_eq_inv_mul]
    exact (mul_le_mul hinv hw.2 hw.1 (by positivity)).trans hcap
  · rw [integral_div,← mul_div_assoc,div_self hpos.ne']
    linarith only [one_le_pow₀ q.hl (n:=2)]
  · simp_rw [div_eq_inv_mul,mul_pow,integral_const_mul,mul_left_comm (d:ℝ)]
    have hN : 0 ≤ (d:ℝ)*∫ ω, (r ω)^2 ∂μ :=
      mul_nonneg q.hp.le (integral_nonneg fun _ => sq_nonneg _)
    exact (mul_le_mul hRsq hsq hN (by positivity)).trans hs

open Field.Fine Field.Fine.Refined in
/-- Section 7's actual-tail moment and error bounds for the two tests
without extra hitting marks, m and the normalized clipped vacancy. -/
def FinePosteriorTests : Prop :=
  ∀ {V : Type} {d : ℕ} {N : V → Fin d → V} {v : V} {a : Forward N}
    {μ : Measure (V → Bool)} [IsProbabilityMeasure μ]
    {n : ℕ → ℕ} {G : ∀ k, Graph (n k)} {σ : ∀ k, Fin (n k) → Bool}
    {c : ∀ k, RandomCover N v (G k) (σ k)} {l τ : ℝ} {h₀ : 0 ≤ l},
    GibbsBalls a μ l h₀ → CoverLimit N v c μ id → Degree d →
    0 < l → l ≤ 1.05 → l/(1+l) ≤ 0.5002 → 0 < τ → τ ≤ power d (-0.245) →
    (∀ᶠ k in atTop, 0 < n k) → (∀ k i, ((G k).neighborSet i).ncard = d) →
    (∀ᶠ k in atTop, Hit.Claim d (n k) (G k) ∧ Cut.Estimate d (n k) (G k)) →
    ∀ p : V → (V → Bool) → ℝ,
      (∀ w, TailPosterior N μ w (p w)) →
      (∀ w, ∀ᵐ ω ∂μ, Aligned l (p w ω, fun j => p (N w j) ω)) →
      (∀ w ∈ radius N 1 v, ∀ᵐ ω ∂μ, p w ω ≠ τ) →
      let S := (d:ℝ)*∫ ω, (if τ < p v ω then (1:ℝ) else 0) ∂μ
      let B := (d:ℝ)*∫ ω, upper τ (p v ω) ∂μ
      let m := fun ω => lower τ (p v ω)
      let M := (d:ℝ)*∫ ω, m ω ∂μ
      let r := lowExteriorWeight N v p τ (Hit.M₀ d)
      let R₀ := (d:ℝ)*∫ ω, r ω ∂μ
      let A := tailLowRow N v p τ
      let ξ := fineTailDefect N v p l τ
      let cost := fun f : (V → Bool) → ℝ =>
        |(d:ℝ)*∫ ω, f ω*(A ω-M) ∂μ| + (d:ℝ)*∫ ω, f ω*ξ ω ∂μ
      S ≤ L d^4 → L d-0.1 ≤ B → B ≤ L d+2*log (L d) →
      M ≤ 0.0002 → (d:ℝ)*∫ ω, (m ω)^2 ∂μ ≤ power d (-0.489) →
      |R₀-d*exp (-B)| ≤ power d (-0.243) ∧
      (d:ℝ)*∫ ω, (r ω)^2 ∂μ ≤ power d (-0.492) ∧
      1/2 ≤ L d^2*R₀ ∧ cost m ≤ 2*power d (-0.244) ∧
      cost (fun ω => r ω/R₀) ≤ 2*power d (-0.244)

set_option maxHeartbeats 1300000 in
open Field.Fine Field.Fine.Refined in
theorem fine_posterior_tests_proved : FinePosteriorTests := by
  intro V d N v a μ hμ n G σ c l τ h₀ h hc q hl hl' hθ hτ₀ hτ hpos hreg he
    p hp ha hno S B m M r R₀ A ξ cost hS hB hB' hM hM₂
  have hv₀ : v ∈ radius N 1 v := by simp [radius]
  have hn (j : Fin d) : N v j ∈ radius N 1 v := in_radius N 0 v j (by simp [radius])
  have hb (w : V) : ∀ᵐ ω ∂μ, 0 ≤ p w ω ∧ p w ω ≤ 1 := by
    filter_upwards [ha w] with ω hw
    exact ⟨(hw.equation hl).1.le,(hw.equation hl).2.1.trans (hθ.trans (by norm_num))⟩
  obtain ⟨φ,_,hφ⟩ := h.tail_common_sites (radius N 1 v) p hp hb
  let R := fun k => 2*φ k+2
  let x (ω : V → Bool) : Star d := (p v ω,fun j => p (N v j) ω)
  have hlim : ∀ᵐ ω ∂μ, Tendsto (fun k => msgStar N v ω l (R k)) atTop (𝓝 (x ω)) := by
    filter_upwards [hφ] with ω hw
    exact (hw v hv₀).prodMk_nhds (tendsto_pi_nhds.mpr fun j => hw (N v j) (hn j))
  have hnont : ∀ᵐ ω ∂μ, Nonatom τ (x ω) := by
    filter_upwards [hno v hv₀,ae_all_iff.mpr fun j => hno (N v j) (hn j)] with ω hw hj
    exact ⟨hw,hj⟩
  obtain ⟨hmean,hquad⟩ := hc.tail_fine_vacancy a.rev q hl.le hθ hτ₀ p R hp
    hlim hnont hpos (he.mono fun _ hk => hk.1) hS hB hB'
  let D := power d (-0.245)
  have hD : 0 ≤ D := rpow_nonneg q.hp.le _
  have hcap : 0 ≤ Hit.M₀ d := rpow_nonneg q.hp.le _
  have hr : ∀ᵐ ω ∂μ, 0 ≤ r ω ∧ r ω ≤ Hit.M₀ d := by
    filter_upwards [ae_all_iff.mpr fun j => hb (N v j)] with ω hw
    unfold r lowExteriorWeight
    split
    · exact ⟨le_rfl,hcap⟩
    · exact ⟨le_min hcap (prod_nonneg fun j _ => by
        unfold upper
        split <;> linarith only [(hw j).2]),min_le_left _ _⟩
  obtain ⟨hR,hRpos,hqbox,hqadm⟩ := normalized_fine_vacancy_admissible q r hB' hr hmean hquad
  have hmbox : ∀ᵐ ω ∂μ, 0 ≤ m ω ∧ m ω ≤ D := by
    filter_upwards [hb v] with ω hw
    unfold m lower
    split
    · exact ⟨le_rfl,hD⟩
    · exact ⟨hw.1,(le_of_not_gt ‹¬τ < p v ω›).trans hτ⟩
  have hmadm : FineTailAdmissible d μ m := by
    refine ⟨?_,hM₂⟩
    change M ≤ 10*L d^2
    linarith only [hM,one_le_pow₀ q.hl (n:=2)]
  let clip : ℝ → ℝ := fun t => min D (max 0 t)
  have hc' : Continuous clip := continuous_const.min (continuous_const.max continuous_id)
  have hmeas (b : Option ℝ) : Measurable (exteriorTest (d:=d) τ (Hit.M₀ d) R₀ b) := by
    cases b with
    | none => exact measurable_const.ite (measurableSet_lt measurable_const measurable_fst) measurable_fst
    | some k =>
      have hstar (z : Star d) :
          exteriorStar τ (Hit.M₀ d) z = min (Hit.M₀ d) (treeRow τ z).2.2.2.2 := by
        by_cases he : τ < z.1
        · simp [exteriorStar,treeRow,he,min_eq_right hcap]
        · simp [exteriorStar,treeRow,he]
      change Measurable (fun z : Star d => k*(exteriorStar τ (Hit.M₀ d) z/R₀))
      simp only [hstar]
      exact measurable_const.mul
        ((measurable_const.min (treeRow_measurable τ).snd.snd.snd.snd).div_const _)
  have htest (b : Option ℝ) (f : (V → Bool) → ℝ)
      (hf : ∀ᵐ ω ∂μ, exteriorTest τ (Hit.M₀ d) R₀ b (x ω) = f ω ∧
        0 ≤ f ω ∧ f ω ≤ D) (hfa : FineTailAdmissible d μ f) :
      cost f ≤ 2*power d (-0.244) := by
    let g := exteriorTest (d:=d) τ (Hit.M₀ d) R₀ b
    let t := clip ∘ g
    have htf : (fun ω => t (x ω)) =ᵐ[μ] f := by
      filter_upwards [hf] with ω hw
      simp [t,clip,g,hw.1,max_eq_right hw.2.1,min_eq_right hw.2.2]
    have hadm : FineTailAdmissible d μ (fun ω => t (x ω)) := by
      unfold FineTailAdmissible
      rw [integral_congr_ae htf,integral_congr_ae (htf.mono fun _ hw => congrArg (·^2) hw)]
      exact hfa
    have htc : ∀ᵐ ω ∂μ, ContinuousAt t (x ω) := by
      filter_upwards [hnont] with ω hw
      have hg := exteriorTest_continuousAt (cap:=Hit.M₀ d) (R₀:=R₀) b hw.1 hw.2
      exact hc'.continuousAt.comp_of_eq hg rfl
    have hh := h.tail_fine_test hc q hl hl' hreg (he.mono fun _ hk => hk.2) p hp ha hτ hno t
      (fun z e => congrArg clip (exteriorTest_symmetric τ (Hit.M₀ d) R₀ b z e))
      (hc'.measurable.comp (hmeas b))
      (fun z => ⟨le_min hD (le_max_left 0 (g z)),min_le_left _ _⟩) htc hM hadm hmadm
    change |(d:ℝ)*∫ ω, t (x ω)*(A ω-M) ∂μ|+(d:ℝ)*∫ ω, t (x ω)*ξ ω ∂μ ≤ _ at hh
    rw [integral_congr_ae (htf.mono fun _ hw => congrArg (fun z => z*_) hw),
      integral_congr_ae (htf.mono fun _ hw => congrArg (fun z => z*_) hw)] at hh
    exact hh
  refine ⟨hmean,hquad,hR,htest none m (hmbox.mono fun _ hw => ⟨rfl,hw⟩) hmadm,?_⟩
  refine htest (some 1) (fun ω => r ω/R₀) (hqbox.mono fun ω hw => ⟨?_,hw⟩) hqadm
  change 1*(r ω/R₀) = r ω/R₀
  exact one_mul _

end
end Transition.Band

#print axioms Transition.Band.tail_fine_vacancy_moments
#print axioms Transition.Band.CoverLimit.tail_fine_vacancy
#print axioms Transition.Band.normalized_fine_vacancy_admissible
#print axioms Transition.Band.fine_posterior_tests_proved
