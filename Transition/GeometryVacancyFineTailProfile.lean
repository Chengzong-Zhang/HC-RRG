import Transition.GeometryVacancyFineTailHit
import Mathlib.Topology.Algebra.Module.Cardinality

namespace Transition.Field.Fine.Refined
noncomputable section
open Classical Filter Finset MeasureTheory P8Hardcore Real Vacancy Band
open scoped Topology

variable {V : Type} {d : ℕ} {ν : Measure (V → Bool)} [IsProbabilityMeasure ν]
  {N : V → Fin d → V} {v : V} {l s : ℝ}

private theorem exists_star_nonatom_between (p : V → (V → Bool) → ℝ) (hp : ∀ w, Measurable (p w))
    {a b : ℝ} (hab : a < b) :
    ∃ τ ∈ Set.Ioo a b, ∀ w ∈ Band.radius N 1 v, ∀ᵐ ω ∂ν, p w ω ≠ τ := by
  let S := Band.radius N 1 v
  let bad (w : ↑S) := {b : ℝ | 0 < ν {ω | p w ω = b}}
  have hcnt : (⋃ w : ↑S, bad w).Countable :=
    Set.countable_iUnion fun w => Measure.countable_meas_level_set_pos (μ:=ν) (hp w)
  obtain ⟨τ,hgood,hτ⟩ := (hcnt.dense_compl ℝ).exists_mem_open isOpen_Ioo
    (Set.nonempty_Ioo.mpr hab)
  refine ⟨τ,hτ,fun w hw => ae_iff.mpr ?_⟩
  have hz : ν {ω | p w ω = τ} = 0 := by
    refine le_antisymm (not_lt.mp fun hh => hgood ?_) bot_le
    exact Set.mem_iUnion.mpr ⟨⟨w,hw⟩,hh⟩
  simpa only [not_not] using hz

private theorem exists_star_nonatom (q : Degree d) (p : V → (V → Bool) → ℝ)
    (hp : ∀ w, Measurable (p w)) :
    ∃ τ, Holds d 0.245 τ ∧ ∀ w ∈ Band.radius N 1 v, ∀ᵐ ω ∂ν, p w ω ≠ τ := by
  have hpos : 0 < power d (-0.245) := rpow_pos_of_pos q.hp _
  obtain ⟨τ,hτ,hno⟩ := exists_star_nonatom_between (ν:=ν) (N:=N) (v:=v) p hp (half_lt_self hpos)
  exact ⟨τ,⟨hτ.1.le,hτ.2.le⟩,hno⟩

private theorem integrable_probability_field (p : (V → Bool) → ℝ) (hp : Measurable p)
    (hbox : ∀ᵐ ω ∂ν, 0 ≤ p ω ∧ p ω ≤ 1) : Integrable p ν :=
  (integrable_const (μ:=ν) (1:ℝ)).mono' hp.aestronglyMeasurable
    (hbox.mono fun _ hw => by simpa [Real.norm_eq_abs,abs_of_nonneg hw.1] using hw.2)

/-- The low mass, unmarked vacancy tests, and both refined estimates
are expressed with one cutoff and one posterior on the entire tree. -/
def ExactFineTailProfile (d : ℕ) (T : SimpleGraph V) (v : V)
    (ν : Measure (V → Bool)) (s l : ℝ) : Prop :=
  ∃ (N : V → Fin d → V) (p : V → (V → Bool) → ℝ) (τ : ℝ),
    TreePorts T N ∧ (∀ w, TailPosterior N ν w (p w)) ∧
    (∀ᵐ ω ∂ν, Aligned l (p v ω,fun j => p (N v j) ω)) ∧
    Holds d 0.245 τ ∧ (∀ w ∈ Band.radius N 1 v, ∀ᵐ ω ∂ν, p w ω ≠ τ) ∧
    let m := fun ω => lower τ (p v ω)
    let M := (d:ℝ)*∫ ω, m ω ∂ν
    let B := (d:ℝ)*∫ ω, upper τ (p v ω) ∂ν
    let r := lowExteriorWeight N v p τ (Hit.M₀ d)
    let R₀ := (d:ℝ)*∫ ω, r ω ∂ν
    let A := tailLowRow N v p τ
    let ξ := fineTailDefect N v p l τ
    let cost := fun f : (V → Bool) → ℝ =>
      |(d:ℝ)*∫ ω, f ω*(A ω-M) ∂ν|+(d:ℝ)*∫ ω, f ω*ξ ω ∂ν
    (0 < M ∧ M ≤ 0.0002 ∧ slope d s M (log l) ≤ 13*power d (-0.241) ∧
      |(d:ℝ)*(ν {ω | ω v = true}).toReal-(L d+log l-log M)| ≤ power d (-0.242)) ∧
    |R₀-(d:ℝ)*exp (-B)| ≤ power d (-0.243) ∧
    (d:ℝ)*∫ ω, (r ω)^2 ∂ν ≤ power d (-0.492) ∧
    1/2 ≤ L d^2*R₀ ∧ cost m ≤ 2*power d (-0.244) ∧
    cost (fun ω => r ω/R₀) ≤ 2*power d (-0.244) ∧
    (d:ℝ)*∫ ω, (if 0.498 < p v ω then (1:ℝ) else 0) ∂ν < 3*L d ∧
    ∀ η, τ ≤ η → (∀ w ∈ Band.radius N 1 v, ∀ᵐ ω ∂ν, p w ω ≠ η) →
      (d:ℝ)*∫ ω, (if η < p v ω then (1:ℝ) else 0) ∂ν < 3*L d →
      let u := fun ω => hitStar d τ η (p v ω,fun j => p (N v j) ω)
      let J := (d:ℝ)*∫ ω, (if η < p v ω then (1:ℝ) else 0)*(1-p v ω) ∂ν
      let H := (d:ℝ)*∫ ω, (if η < p v ω then (1:ℝ) else 0)*A ω ∂ν
      (d:ℝ)*exp (-B)*J -
        power d (-0.243) ≤ (d:ℝ)*∫ ω, u ω ∂ν ∧
      cost u ≤ 2*power d (-0.244) ∧
      l*exp (-M)*((d:ℝ)*(∫ ω, u ω ∂ν)-2*power d (-0.244)) ≤ H ∧
      M*J-19*L d*power d (-0.242) ≤ H ∧
      (0 < η → Field.z l η ≤ M →
        0.499*((d:ℝ)*∫ ω, (if η < p v ω then (1:ℝ) else 0)*(M-Field.z l (p v ω)) ∂ν) ≤
          19*L d*power d (-0.242))

def ExactFineTailRefinement (d : ℕ) : Prop :=
  GraphSequenceProperty d (fun n G => Event d n G ∧ Entry d n G) (fun T v ν l =>
    l ≤ exp (5*log (L d)/L d) → ∀ s, Scale d s →
      ¬TreeMarkovLaw T d ν l → ExactFineTailProfile d T v ν s l)

set_option maxHeartbeats 1300000 in
theorem exact_fine_tail_refinement (q : Degree d) (r : Regime d)
    (r₁ : Ready d β) (r₂ : Ready d α) : ExactFineTailRefinement d := by
  intro V _ T v ht hreg n G hg σ c ν hν hc l hlow hG hu s hs hne
  letI := hν
  obtain ⟨hl₀,hθ,hθ',ψ,x,p,hψ,hp,N,φ,hN,hφ,hlim⟩ :=
    tree r ht hreg (hg.mono fun _ hk => hk.1.1) hc hlow hu hG hne
  have hl : 0 < l := by linarith
  have hl' := (r.2.2.2.2 l hl hu).1
  obtain ⟨a⟩ := hN.forward
  have hb := (hN.gibbs_iff.mp hG).balls (treeShape_of_isAcyclic hN a ht.2) hl.le
  obtain ⟨u,hpost,halign⟩ := hb.posterior_field q.pos hl
  have hm (w : V) : Measurable (u w) := ((hpost w).1 0).mono (outside_sub _) le_rfl
  obtain ⟨τ,hτ,hno⟩ := exists_star_nonatom (ν:=ν) (N:=N) (v:=v) q u hm
  obtain ⟨htail,heq⟩ := hb.tail v hφ (x:=x) (by
    filter_upwards [hlim] with ω hw
    exact hw.congr fun k => (hb.field v (φ k) ω).symm)
  have hθ₀ : l/(1+l) ≤ 1 := (div_le_iff₀ (by positivity)).mpr (by linarith)
  have hxu : Integrable (fun ω => (x ω).1) ν := by
    apply integrable_probability_field _ hp.measurable.fst
    filter_upwards [hp.aligned] with ω hw
    exact ⟨(hw.equation hl).1.le,(hw.equation hl).2.1.trans hθ₀⟩
  have huI : Integrable (u v) ν := by
    apply integrable_probability_field _ (hm v)
    filter_upwards [halign v] with ω hw
    exact ⟨(hw.equation hl).1.le,(hw.equation hl).2.1.trans hθ₀⟩
  have hex : u v =ᵐ[ν] fun ω => (x ω).1 :=
    ((hpost v).ae_eq htail huI (hxu.congr heq.symm)).trans heq
  have hv : v ∈ Band.radius N 1 v := by simp [Band.radius]
  have hxno : ∀ᵐ ω ∂ν, (x ω).1 ≠ τ := by
    filter_upwards [hex,hno v hv] with ω he hw
    simpa only [he] using hw
  have hτpos : 0 < τ := (half_pos (rpow_pos_of_pos q.hp _)).trans_le hτ.1
  have hg' : ∀ᶠ k in atTop, Event d (n (ψ k)) (G (ψ k)) :=
    hψ.eventually (hg.mono fun _ hk => hk.1)
  have hentry : ∀ᶠ k in atTop, Entry d (n (ψ k)) (G (ψ k)) :=
    hψ.eventually (hg.mono fun _ hk => hk.2)
  have hp₂ := Realization.tail_profile_at_cutoff hp q hs hg' hl₀ hθ hθ' hu hτ hxno
  let B := (d:ℝ)*∫ ω, upper τ (u v ω) ∂ν
  let M := (d:ℝ)*∫ ω, lower τ (u v ω) ∂ν
  have heM : ((d:ℝ)*∫ ω, lower τ (x ω).1 ∂ν) = M :=
    congrArg (fun z : ℝ => (d:ℝ)*z)
      (integral_congr_ae (hex.mono fun _ hw => congrArg (lower τ) hw.symm))
  have hmq : (d:ℝ)*∫ ω, (lower τ (u v ω))^2 ∂ν ≤ power d (-0.489) :=
    hp₂.2.2.2.2.1.trans_eq' (congrArg (fun z : ℝ => (d:ℝ)*z)
      (integral_congr_ae (hex.mono fun _ hw => congrArg (fun z => (lower τ z)^2) hw)))
  dsimp only at hp₂
  rw [heM] at hp₂
  have hd (t : ℝ) : Holds d t (power d (-t)) := ⟨half_le_self (rpow_nonneg q.hp.le _),le_rfl⟩
  have hlevels : Levels d (power d (-0.105)) (power d (-0.180)) (power d (-0.225)) τ :=
    ⟨hd _,hd _,hd _,hτ⟩
  have hband := Realization.tail_band_counts hp q r₁ r₂ hs hg' hentry hθ hθ' hu hlevels
  let C (a : ℝ) := (d:ℝ)*limitTest x ν a false
  let W (a : ℝ) := (d:ℝ)*limitTest x ν a true
  have hc' (a : ℝ) : C a = (d:ℝ)*∫ ω, (if a < u v ω then (1:ℝ) else 0) ∂ν :=
    congrArg (fun z : ℝ => (d:ℝ)*z) (integral_congr_ae (hex.mono fun ω hw => by simp [test,hw]))
  have hw' (a : ℝ) : W a = (d:ℝ)*∫ ω, upper a (u v ω) ∂ν :=
    congrArg (fun z : ℝ => (d:ℝ)*z) (integral_congr_ae (hex.mono fun ω hw => by
      by_cases he : a < (x ω).1 <;> simp [test,upper,hw,he]))
  have hb₁ : B ≤ L d+2*log (L d) := by
    have hsub : C 0.498 ≤ C 0.35 := hband.1.2.2.2.1
    have hcost : 0.0015*(C 0.35-C 0.498) ≤ (l/(1+l))*C 0.35-W 0.35 :=
      hband.1.2.2.2.2.1
    have hD : 0 ≤ (l/(1+l))*C 0.35-W 0.35 := by
      linarith only [hsub,hcost]
    have hbound := hband.2.2.2.2.2
    have hpow : power d (-0.241) ≤ 1 := rpow_le_one_of_one_le_of_nonpos q.one (by norm_num)
    change W τ ≤ l/(1+l)*s-0.5*(l/(1+l)*C 0.35-W 0.35)-
      0.02*max 0 (s-C 0.35)+9*power d (-0.241) at hbound
    rw [hw' τ] at hbound
    change B ≤ _ at hbound
    linarith only [hbound,hD,hpow,theta_scale q hs hl hu,q.loglo,
      le_max_left (0:ℝ) (s-C 0.35)]
  have hes : ∀ᶠ k in atTop, Entry d (n k) (G k) ∧ SaturationEvent d (n k) (G k) :=
    hg.mono fun _ hk => ⟨hk.2,hk.1.1.2.2⟩
  have hB0 := (strict r₁ r₂ hs hp hθ hθ' (hψ.eventually hes) (hd β).1 (hd β).2).1
  have hτβ : τ ≤ power d (-β) := hτ.2.trans (q.mono (by norm_num [β]))
  have hmono : W (power d (-β)) ≤ W τ := by
    rw [hw',hw']
    apply mul_le_mul_of_nonneg_left _ q.hp.le
    have hint (a : ℝ) : Integrable (fun ω => upper a (u v ω)) ν := by
      have hmeas : Measurable (fun ω => upper a (u v ω)) :=
        (hm v).ite (measurableSet_lt measurable_const (hm v)) measurable_const
      apply integrable_probability_field _ hmeas
      filter_upwards [halign v] with ω hw
      unfold upper
      split
      · exact ⟨(hw.equation hl).1.le,(hw.equation hl).2.1.trans hθ₀⟩
      · norm_num
    apply integral_mono_ae (hint _) (hint _)
    filter_upwards [halign v] with ω hw
    have hnon := (hw.equation hl).1.le
    by_cases he : power d (-β) < u v ω
    · simp [upper,he,hτβ.trans_lt he]
    · by_cases he' : τ < u v ω <;> simp [upper,he,he',hnon]
  have hb₀ : L d-0.1 ≤ B := by
    have he := hB0.trans hmono
    change 1*(L d-0.1) ≤ W τ at he
    rw [one_mul,hw' τ] at he
    exact he
  have hsize := hband.2.2.2.1
  change C τ ≤ _ at hsize
  rw [hc' τ] at hsize
  obtain ⟨k₀,hk₀⟩ := eventually_atTop.mp hg
  let φ₀ (k : ℕ) := k+k₀
  have hφ₀ : Tendsto φ₀ atTop atTop :=
    tendsto_atTop_mono (fun k => Nat.le_add_right k k₀) tendsto_id
  have hcover : CoverLimit N v (fun k => (c (φ₀ k)).toCover hN) ν id :=
    ⟨read_measurable,fun S => tendsto_pi_nhds.mpr fun a => (hc.cylinder S a).comp hφ₀⟩
  have hreg' (k : ℕ) (i : Fin (n (φ₀ k))) : ((G (φ₀ k)).neighborSet i).ncard = d :=
    (hk₀ _ (by unfold φ₀; omega)).1.1.1.2 i
  have hpos' : ∀ᶠ k in atTop, 0 < n (φ₀ k) :=
    hφ₀.eventually (hg.mono fun _ hk => hk.1.2.2.2.2)
  have hcut' : ∀ᶠ k in atTop, Hit.Claim d (n (φ₀ k)) (G (φ₀ k)) ∧
      Cut.Estimate d (n (φ₀ k)) (G (φ₀ k)) := by
    have hh : ∀ᶠ k in atTop, Hit.Claim d (n k) (G k) ∧ Cut.Estimate d (n k) (G k) :=
      hg.mono fun _ hk => ⟨hk.1.2.2.1,hk.1.2.2.2.1⟩
    exact hφ₀.eventually hh
  have htests := fine_posterior_tests_proved hb hcover q hl hl' (hθ'.trans (by norm_num))
    hτpos hτ.2 hpos' hreg' hcut' u hpost halign hno hsize hb₀ hb₁ hp₂.2.1 hmq
  obtain ⟨hrmean,hrquad,hrpos,hmtest,hqtest⟩ := htests
  have htop : (d:ℝ)*∫ ω, (if 0.498 < u v ω then (1:ℝ) else 0) ∂ν < 3*L d := by
    rw [← hc' 0.498]
    have hts : C 0.35 ≤ s+1/d := hband.1.2.1
    have hsub : C 0.498 ≤ C 0.35 := hband.1.2.2.2.1
    have hsd := (scale_sandwich q.pos q.hL hs).2.1
    have hinv : 1/(d:ℝ) ≤ 1 := (div_le_one q.hp).mpr q.one
    linarith only [hts,hsub,hsd,hinv,q.hL]
  refine ⟨N,u,τ,hN,hpost,halign v,hτ,hno,⟨hp₂.1,hp₂.2.1,hp₂.2.2.1,hp₂.2.2.2.1⟩,
    hrmean,hrquad,hrpos,hmtest,hqtest,htop,?_⟩
  intro η hτη hη hY U J Astar
  have hmA : FineTailAdmissible d ν (fun ω => lower τ (u v ω)) := by
    refine ⟨?_,hmq⟩
    change M ≤ 10*L d^2
    linarith only [hp₂.2.1,one_le_pow₀ q.hl (n:=2)]
  have hhit := hb.tail_fine_threshold_hit hcover q hl (hθ'.trans (by norm_num)) hτη hreg' hpos'
    (hcut'.mono fun _ hk => hk.1) u hpost halign hno hη hsize hb₀ hb₁ hY
  have htest := hb.tail_fine_threshold_test hcover q hl hl' hreg' (hcut'.mono fun _ hk => hk.2)
    u hpost halign hτ.2 hno hη hb₀ hrmean hrquad hp₂.2.1 hmA
  let C₀ := l*exp (-M)
  have haff : C₀*((d:ℝ)*(∫ ω, U ω ∂ν)-2*power d (-0.244)) ≤ Astar := by
    have hf := hb.tail_fine_threshold_affine hcover q hl hl' hreg' (hcut'.mono fun _ hk => hk.2)
        u hpost halign hτ.2 hno hη hb₀ hrmean hrquad hp₂.2.1 hmA
    have hx := hb.tail_fine_hit_flip hcover hl u hpost halign hno hη
    refine hf.trans_eq (congrArg (fun z : ℝ => (d:ℝ)*z) ?_)
    refine Eq.trans ?_ hx.symm
    apply integral_congr_ae
    exact Eventually.of_forall fun _ => mul_comm _ _
  have hrow : M*J-19*L d*power d (-0.242) ≤ Astar := by
    have hmatch := hp₂.2.2.2.2.2
    change |M-C₀*((d:ℝ)*exp (-((d:ℝ)*∫ ω, upper τ (x ω).1 ∂ν)))| ≤ _ at hmatch
    rw [← show W τ = (d:ℝ)*∫ ω, upper τ (x ω).1 ∂ν from by
      unfold W limitTest
      apply congrArg (fun z : ℝ => (d:ℝ)*z)
      apply integral_congr_ae
      exact Eventually.of_forall fun ω => by by_cases he : τ < (x ω).1 <;> simp [test,upper,he],
      hw' τ] at hmatch
    change |M-C₀*((d:ℝ)*exp (-B))| ≤ _ at hmatch
    change (d:ℝ)*exp (-B)*J-power d (-0.243) ≤ (d:ℝ)*∫ ω, U ω ∂ν at hhit
    have hpositive : 0 ≤ C₀ := by unfold C₀; positivity
    have hC₀ : C₀ ≤ 1.05 := by
      unfold C₀
      exact (mul_le_of_le_one_right hl.le (exp_le_one_iff.mpr (neg_nonpos.mpr hp₂.1.le))).trans hl'
    have hJ : Measurable (fun ω => (if η < u v ω then (1:ℝ) else 0)) := by
      exact measurable_const.ite (measurableSet_lt measurable_const (hm v)) measurable_const
    have hJi : Integrable (fun ω => (if η < u v ω then (1:ℝ) else 0)) ν := by
      apply integrable_probability_field _ hJ
      exact Eventually.of_forall fun _ => by split <;> norm_num
    have hJbound : ∀ᵐ ω ∂ν,
        0 ≤ (if η < u v ω then (1:ℝ) else 0)*(1-u v ω) ∧
        (if η < u v ω then (1:ℝ) else 0)*(1-u v ω) ≤ (if η < u v ω then 1 else 0) := by
      filter_upwards [halign v] with ω hw
      have he := hw.equation hl
      split <;> simp [he.1.le,sub_nonneg.mpr (he.2.1.trans hθ₀)]
    have hJi' : Integrable (fun ω => (if η < u v ω then (1:ℝ) else 0)*(1-u v ω)) ν := by
      apply integrable_probability_field _ (hJ.mul (measurable_const.sub (hm v)))
      exact hJbound.mono fun ω hw => ⟨hw.1,hw.2.trans (by split <;> norm_num)⟩
    have hJ₀ : 0 ≤ J :=
      mul_nonneg q.hp.le (integral_nonneg_of_ae (hJbound.mono fun _ hw => hw.1))
    have hJ₁ : J ≤ 3*L d :=
      (mul_le_mul_of_nonneg_left (integral_mono_ae hJi' hJi (hJbound.mono fun _ hw => hw.2))
        q.hp.le).trans hY.le
    have hbal := mul_le_mul_of_nonneg_right (abs_le.mp hmatch).2 hJ₀
    have hrows := mul_le_mul_of_nonneg_left hhit hpositive
    have he : power d (-0.244) ≤ power d (-0.243) := q.mono (by norm_num)
    have he' : 0 ≤ power d (-0.243) := rpow_nonneg q.hp.le _
    have hz : 0 ≤ L d := zero_le_one.trans q.hl
    have hε := mul_le_mul_of_nonneg_left he (show 0 ≤ 2*C₀ by positivity)
    have hh := mul_le_mul_of_nonneg_right hC₀ (show 0 ≤ 3*power d (-0.243) by positivity)
    have hJ₁' := mul_le_mul_of_nonneg_left hJ₁ (show 0 ≤ 5*power d (-0.243) by positivity)
    have hpower := mul_le_mul_of_nonneg_left (q.mono (by norm_num : (0.242:ℝ) ≤ 0.243))
      (show 0 ≤ 19*L d by positivity)
    have hL₁ := mul_le_mul_of_nonneg_right q.hl he'
    nlinarith only [haff,hbal,hrows,hε,hh,hJ₁',hpower,hL₁,he']
  refine ⟨hhit,htest,haff,hrow,?_⟩
  intro heta hetaM
  exact tail_fine_threshold_shortfall q hl hθ' heta hetaM u hpost (halign v) hrow


def ExactFineTailWhp : Prop :=
  ∀ᶠ d : ℕ in atTop, WithHighProbabilityDegree d (fun n G => Event d n G ∧ Entry d n G) ∧
    ExactFineTailRefinement d

theorem exact_fine_tail_whp_proved : ExactFineTailWhp := by
  filter_upwards [degree_large,regime_eventually,event_whp,entry_whp,fine_ready] with d hd hr he hn hr'
  exact ⟨Vacancy.joint_event he hn,exact_fine_tail_refinement hd hr hr'.1 hr'.2⟩

set_option maxHeartbeats 900000 in
/-- Let strictly larger nonatoms approach the effective-field cutoff.
This preserves the strict top group, including when its boundary has
positive measure. -/
theorem tail_fine_strict_top_shortfall (q : Degree d) (hl : 0 < l)
    (p : V → (V → Bool) → ℝ) (hp : ∀ w, TailPosterior N ν w (p w))
    (ha : ∀ᵐ ω ∂ν, Aligned l (p v ω,fun j => p (N v j) ω))
    {τ M E : ℝ} (hτ : τ ≤ 0.498) (hM : 0 ≤ M)
    (hTop : (d:ℝ)*∫ ω, (if 0.498 < p v ω then (1:ℝ) else 0) ∂ν < 3*L d)
    (hshort : ∀ η, τ ≤ η → (∀ w ∈ Band.radius N 1 v, ∀ᵐ ω ∂ν, p w ω ≠ η) →
      (d:ℝ)*∫ ω, (if η < p v ω then (1:ℝ) else 0) ∂ν < 3*L d →
      0 < η → Field.z l η ≤ M →
      0.499*((d:ℝ)*∫ ω, (if η < p v ω then (1:ℝ) else 0)*(M-Field.z l (p v ω)) ∂ν) ≤ E) :
    0.499*((d:ℝ)*∫ ω, (if 0.498 < p v ω then max 0 (M-Field.z l (p v ω)) else 0) ∂ν) ≤ E := by
  let z₀ := h (log l-M)
  let cut := max 0.498 z₀
  have hz₀ : 0 < z₀ ∧ z₀ < 1 := by
    unfold z₀ h
    exact ⟨div_pos (exp_pos _) (by positivity),(div_lt_one (by positivity)).mpr (by linarith)⟩
  have hcut : cut < 1 := max_lt (by norm_num) hz₀.2
  have hlcut : (0.498:ℝ) ≤ cut := le_max_left _ _
  have hzl : Field.z l z₀ = M := by
    unfold z₀
    rw [Field.z_logistic hl]
    ring
  have hμ (w : V) : Measurable (p w) := ((hp w).1 0).mono (outside_sub _) le_rfl
  choose η hη hno using fun k : ℕ =>
    exists_star_nonatom_between (ν:=ν) (N:=N) (v:=v) p hμ
      (show cut < min 1 (cut+1/((k:ℝ)+1)) from
        lt_min hcut (lt_add_of_pos_right _ (by positivity)))
  have hη₀ (k : ℕ) : 0 < η k := (by norm_num : (0:ℝ) < 0.498).trans_le
    (hlcut.trans (hη k).1.le)
  have hη₁ (k : ℕ) : η k < 1 := (hη k).2.trans_le (min_le_left _ _)
  have hηz (k : ℕ) : Field.z l (η k) ≤ M := by
    have he := Field.z_order hl hz₀.1 ((le_max_right (0.498:ℝ) z₀).trans (hη k).1.le) (hη₁ k)
    have hnn : 0 ≤ (η k-z₀)/(η k+z₀) :=
      div_nonneg (sub_nonneg.mpr ((le_max_right _ _).trans (hη k).1.le)) (add_nonneg (hη₀ k).le hz₀.1.le)
    linarith only [he,hnn,hzl]
  have hsize (k : ℕ) : (d:ℝ)*∫ ω, (if η k < p v ω then (1:ℝ) else 0) ∂ν < 3*L d := by
    have hI (a : ℝ) : Integrable (fun ω => if a < p v ω then (1:ℝ) else 0) ν := by
      apply integrable_probability_field _
        (measurable_const.ite (measurableSet_lt measurable_const (hμ v)) measurable_const)
      exact Eventually.of_forall fun _ => by split <;> norm_num
    apply lt_of_le_of_lt (mul_le_mul_of_nonneg_left
      (integral_mono (hI (η k)) (hI 0.498) ?_) q.hp.le) hTop
    intro ω
    change (if η k < p v ω then (1:ℝ) else 0) ≤ (if 0.498 < p v ω then (1:ℝ) else 0)
    by_cases he : η k < p v ω
    · simp [he,hlcut.trans_lt ((hη k).1.trans he)]
    · by_cases ht : 0.498 < p v ω <;> simp [he,ht]
  let g (k : ℕ) (ω : V → Bool) := if η k < p v ω then (M-Field.z l (p v ω)) else 0
  let g₀ (ω : V → Bool) := if cut < p v ω then (M-Field.z l (p v ω)) else 0
  have hmz : Measurable (fun ω => M-Field.z l (p v ω)) := by
    apply measurable_const.sub
    exact Real.measurable_log.comp ((measurable_const.mul (measurable_const.sub (hμ v))).div (hμ v))
  have hbound (k : ℕ) : 0.499*((d:ℝ)*∫ ω, g k ω ∂ν) ≤ E := by
    have hh := hshort (η k) (hτ.trans (hlcut.trans (hη k).1.le)) (hno k) (hsize k) (hη₀ k) (hηz k)
    simpa only [g,ite_mul,one_mul,zero_mul] using hh
  have hlim : Tendsto (fun k => ∫ ω, g k ω ∂ν) atTop (𝓝 (∫ ω, g₀ ω ∂ν)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => M)
      (fun k => (hmz.ite (measurableSet_lt measurable_const (hμ v)) measurable_const).aestronglyMeasurable)
      (integrable_const _) ?_ ?_
    · intro k
      filter_upwards [ha] with ω hw
      have he := hw.equation hl
      have hp₁ : p v ω < 1 := he.2.1.trans_lt ((div_lt_one (by positivity)).mpr (by linarith))
      have hz : 0 ≤ Field.z l (p v ω) := by
        rw [he.2.2.2]
        exact sum_nonneg fun j _ => (he.2.2.1 j).1.le.trans
          (Field.phi_lower he.1.le (he.2.2.1 j).1.le (he.2.2.1 j).2.2)
      unfold g
      split
      next hp =>
        have ht := Field.z_order hl (hη₀ k) hp.le hp₁
        have hnn : 0 ≤ (p v ω-η k)/(p v ω+η k) := div_nonneg (sub_nonneg.mpr hp.le)
          (add_pos he.1 (hη₀ k)).le
        have he' : 0 ≤ M-Field.z l (p v ω) := by linarith only [ht,hnn,hηz k]
        rw [Real.norm_eq_abs,abs_of_nonneg he']
        exact sub_le_self _ hz
      next => simpa using hM
    · exact Eventually.of_forall fun ω => by
        apply tendsto_const_nhds.congr'
        by_cases he : cut < p v ω
        · filter_upwards [tendsto_one_div_add_atTop_nhds_zero_nat.eventually
            (gt_mem_nhds (sub_pos.mpr he))] with k hk
          have hlt := (hη k).2.trans_le (min_le_right _ _)
          have hηp : η k < p v ω := by linarith only [hlt,hk]
          simp [g,g₀,he,hηp]
        · exact Eventually.of_forall fun k => by
            have hh : ¬ η k < p v ω := fun hlt => he ((hη k).1.trans hlt)
            simp [g,g₀,he,hh]
  have hfinal := le_of_tendsto ((hlim.const_mul (d:ℝ)).const_mul (0.499:ℝ)) (Eventually.of_forall hbound)
  refine hfinal.trans_eq' (congrArg (fun a : ℝ => 0.499*((d:ℝ)*a)) (integral_congr_ae ?_))
  filter_upwards [ha] with ω hw
  have he := hw.equation hl
  have hp₁ : p v ω < 1 := he.2.1.trans_lt ((div_lt_one (by positivity)).mpr (by linarith))
  by_cases htop : 0.498 < p v ω
  · by_cases hzero : z₀ < p v ω
    · have hh := Field.z_order hl hz₀.1 hzero.le hp₁
      have hn : 0 ≤ (p v ω-z₀)/(p v ω+z₀) := div_nonneg (sub_nonneg.mpr hzero.le)
        (add_pos he.1 hz₀.1).le
      have hz : 0 ≤ M-Field.z l (p v ω) := by linarith only [hh,hn,hzl]
      simp [g₀,htop,show cut < p v ω from max_lt htop hzero,max_eq_right hz]
    · have hh := Field.z_order hl he.1 (le_of_not_gt hzero) hz₀.2
      have hn : 0 ≤ (z₀-p v ω)/(z₀+p v ω) := div_nonneg (sub_nonneg.mpr (le_of_not_gt hzero))
        (add_pos hz₀.1 he.1).le
      have hz : M-Field.z l (p v ω) ≤ 0 := by linarith only [hh,hn,hzl]
      have hfalse : ¬ cut < p v ω := fun he => hzero ((le_max_right _ _).trans_lt he)
      simp [g₀,htop,hfalse,max_eq_left hz]
  · have hfalse : ¬ cut < p v ω := fun he => htop (hlcut.trans_lt he)
    simp [g₀,htop,hfalse]

def ExactFineTopShortfall (d : ℕ) : Prop :=
  GraphSequenceProperty d (fun n G => Event d n G ∧ Entry d n G) (fun {V} T v ν l =>
    l ≤ exp (5*log (L d)/L d) → ∀ s, Scale d s → ¬TreeMarkovLaw T d ν l →
    ∃ (N : V → Fin d → V) (p : V → (V → Bool) → ℝ) (τ : ℝ),
      TreePorts T N ∧ (∀ w, TailPosterior N ν w (p w)) ∧ Holds d 0.245 τ ∧
      let M := (d:ℝ)*∫ ω, lower τ (p v ω) ∂ν
      0 < M ∧
      0.499*((d:ℝ)*∫ ω, (if 0.498 < p v ω then max 0 (M-Field.z l (p v ω)) else 0) ∂ν) ≤
        19*L d*power d (-0.242))

theorem exact_fine_top_shortfall (q : Degree d) (hr : ExactFineTailRefinement d) :
    ExactFineTopShortfall d := by
  intro V _ T v ht hreg n G hg σ c ν hν hc l hlow hG hu s hs hne
  letI := hν
  obtain ⟨N,p,τ,hN,hp,ha,hτ,_,hprofile,_,_,_,_,_,htop,hmark⟩ :=
    hr V T v ht hreg n G hg σ c ν hν hc l hlow hG hu s hs hne
  have hl : 0 < l := (div_pos one_pos (mul_pos (by norm_num : (0:ℝ) < 2) q.hp)).trans_le hlow
  have hτ' : τ ≤ 0.498 := hτ.2.trans
    ((width q (by norm_num : (0.0001:ℝ) ≤ 0.245)).trans (by norm_num))
  refine ⟨N,p,τ,hN,hp,hτ,hprofile.1,?_⟩
  exact tail_fine_strict_top_shortfall q hl p hp ha hτ' hprofile.1.le htop
    (fun η hη hno ht hη₀ hηM => (hmark η hη hno ht).2.2.2.2 hη₀ hηM)

def FineTopShortfallWhp : Prop :=
  ∀ᶠ d : ℕ in atTop, WithHighProbabilityDegree d (fun n G => Event d n G ∧ Entry d n G) ∧
    ExactFineTopShortfall d

theorem fine_top_shortfall_whp_proved : FineTopShortfallWhp := by
  filter_upwards [degree_large,exact_fine_tail_whp_proved] with d q hd
  exact ⟨hd.1,exact_fine_top_shortfall q hd.2⟩

end
end Transition.Field.Fine.Refined

#print axioms Transition.Field.Fine.Refined.exact_fine_tail_whp_proved
#print axioms Transition.Field.Fine.Refined.fine_top_shortfall_whp_proved
