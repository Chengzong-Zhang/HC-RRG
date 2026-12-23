import Transition.GeometryVacancyFineNearTheorem
import Transition.GeometryVacancyFineRampLaw
import Transition.GeometryVacancyFieldTailGlobal
import Mathlib.Topology.Algebra.Module.Cardinality

namespace Transition.Field.Fine.Refined
noncomputable section
open Classical Filter Finset MeasureTheory P8Hardcore Real Vacancy Band
open scoped Topology

variable {V : Type} {d : ℕ} {ν : Measure (V → Bool)} [IsProbabilityMeasure ν]
  {n : ℕ → ℕ} {F : ∀ k, Graph (n k)} {p : ∀ k, Fin (n k) → ℝ}
  {x : (V → Bool) → Star d} {v : V} {l s : ℝ}

private theorem low_ramp_weight_lip (f w : ℝ → ℝ) {K Lw : ℝ}
    (hf : ∀ z, 0 ≤ f z ∧ f z ≤ 1)
    (hK : ∀ z z', |f z-f z'| ≤ K*|z-z'|) :
    (∀ z ∈ Set.Icc (0:ℝ) 1, 0 ≤ w z ∧ w z ≤ 1) →
    (∀ z ∈ Set.Icc (0:ℝ) 1, ∀ z' ∈ Set.Icc (0:ℝ) 1,
      |w z-w z'| ≤ Lw*|z-z'|) →
    ∀ z ∈ Set.Icc (0:ℝ) 1, ∀ z' ∈ Set.Icc (0:ℝ) 1,
      |f z*w z-f z'*w z'| ≤ (K+Lw)*|z-z'| := by
  intro hbox hLw z hz z' hz'
  rw [show f z*w z-f z'*w z' = (f z-f z')*w z+f z'*(w z-w z') by ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul,abs_of_nonneg (hbox z hz).1,abs_of_nonneg (hf z').1,add_mul]
  exact add_le_add ((mul_le_of_le_one_right (abs_nonneg _) (hbox z hz).2).trans (hK z z'))
    ((mul_le_of_le_one_left (abs_nonneg _) (hf z').2).trans (hLw z hz z' hz'))

/-- Cutoff tests of the projected Gibbs approximants at a nonatom. -/
theorem tail_low_weight_limit (h : Realization F l ν v x p) {τ Lw : ℝ}
    (hτ : 0 < τ) (hno : ∀ᵐ ω ∂ν, (x ω).1 ≠ τ)
    (w : ℝ → ℝ) (hw : Continuous w) (hLw₀ : 0 ≤ Lw)
    (hwbox : ∀ z ∈ Set.Icc (0:ℝ) 1, 0 ≤ w z ∧ w z ≤ 1)
    (hwLip : ∀ z ∈ Set.Icc (0:ℝ) 1, ∀ z' ∈ Set.Icc (0:ℝ) 1,
      |w z-w z'| ≤ Lw*|z-z'|) :
    let f := fun z => if τ < z then (0:ℝ) else w z
    Tendsto (fun k => (d:ℝ)*rateAvg (f ∘ p k)) atTop (𝓝 ((d:ℝ)*∫ ω, f (x ω).1 ∂ν)) := by
  intro f
  let a (r : ℕ) (z : ℝ) := ramp τ 0 r (2*τ-z)
  let b (r : ℕ) (z : ℝ) := 1-ramp τ 0 r z
  have ha (r : ℕ) (z : ℝ) : 0 ≤ a r z ∧ a r z ≤ 1 := ramp_unit _ _ _ _
  have hb (r : ℕ) (z : ℝ) : 0 ≤ b r z ∧ b r z ≤ 1 :=
    ⟨sub_nonneg.mpr (ramp_unit _ _ _ _).2, sub_le_self _ (ramp_unit _ _ _ _).1⟩
  have hineq (r : ℕ) {z : ℝ} (hz : 0 ≤ w z) : a r z*w z ≤ f z ∧ f z ≤ b r z*w z := by
    by_cases he : τ < z
    · have hz' : (r:ℝ)/τ*(2*τ-z-τ) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith)
      exact ⟨by simp [a,ramp,f,he,max_eq_right (by simpa using hz')],
        by simpa [f,he] using mul_nonneg (hb r z).1 hz⟩
    · have hz' : (r:ℝ)/τ*(z-τ) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith)
      exact ⟨by simpa [f,he] using mul_le_of_le_one_left hz (ha r z).2,
        by simp [b,ramp,f,he,max_eq_right (by simpa using hz')]⟩
  have hlip₁ (r : ℕ) (z z' : ℝ) : |a r z-a r z'| ≤ (r:ℝ)/τ*|z-z'| := by
    simpa only [a,show 2*τ-z-(2*τ-z') = -(z-z') by ring,abs_neg] using
      ramp_lip hτ 0 r (2*τ-z) (2*τ-z')
  have hlip₂ (r : ℕ) (z z' : ℝ) : |b r z-b r z'| ≤ (r:ℝ)/τ*|z-z'| := by
    simpa only [b,show 1-ramp τ 0 r z-(1-ramp τ 0 r z') = -(ramp τ 0 r z-ramp τ 0 r z') by ring,abs_neg]
      using ramp_lip hτ 0 r z z'
  have hca (r : ℕ) : Continuous (fun z => a r z*w z) := by unfold a ramp; fun_prop
  have hcb (r : ℕ) : Continuous (fun z => b r z*w z) := by unfold b ramp; fun_prop
  have hu : ∀ᵐ ω ∂ν, 0 ≤ (x ω).1 ∧ (x ω).1 ≤ 1 := by
    have hl := (h.localData 0).activity
    have hθ : l/(1+l) ≤ 1 := (div_le_iff₀ (by positivity)).mpr (by linarith)
    filter_upwards [h.aligned] with ω hw
    exact ⟨(hw.equation hl).1.le,(hw.equation hl).2.1.trans hθ⟩
  have hdconv (u : ℕ → ℝ → ℝ) (hu₀ : ∀ r z, 0 ≤ u r z ∧ u r z ≤ 1)
      (hu₁ : ∀ r, Continuous (fun z => u r z*w z))
      (hlim : ∀ᵐ ω ∂ν, Tendsto (fun r => u r (x ω).1*w (x ω).1) atTop
        (𝓝 (f (x ω).1))) :
      Tendsto (fun r => ∫ ω, u r (x ω).1*w (x ω).1 ∂ν) atTop
        (𝓝 (∫ ω, f (x ω).1 ∂ν)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => 1) (fun r =>
      ((hu₁ r).measurable.comp h.measurable.fst).aestronglyMeasurable)
      (integrable_const _) ?_ hlim
    intro r
    filter_upwards [hu] with ω hω
    have hw' := hwbox _ hω
    rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (hu₀ _ _).1 hw'.1)]
    exact mul_le_one₀ (hu₀ _ _).2 hw'.1 hw'.2
  have hal := hdconv a ha hca (by
    filter_upwards [hno] with ω hω
    have he := (ramp_limit hτ (j:=0) le_rfl (2*τ-(x ω).1)).mul_const (w (x ω).1)
    rcases lt_or_gt_of_ne hω with hlt|hgt
    · simpa [a,f,not_lt_of_ge hlt.le,show τ < 2*τ-(x ω).1 by linarith] using he
    · simpa [a,f,hgt,show ¬ τ < 2*τ-(x ω).1 by linarith] using he)
  have hbl := hdconv b hb hcb (Eventually.of_forall fun ω => by
    have he := ((ramp_limit hτ (j:=0) le_rfl (x ω).1).const_sub 1).mul_const (w (x ω).1)
    by_cases hh : τ < (x ω).1 <;> simpa [b,f,hh] using he)
  let u := ∫ ω, f (x ω).1 ∂ν
  have hlim : Tendsto (fun k => rateAvg (f ∘ p k)) atTop (𝓝 u) := by
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    obtain ⟨r,hr₁,hr₂⟩ := ((Metric.tendsto_nhds.mp hal (ε/2) (half_pos hε)).and
      (Metric.tendsto_nhds.mp hbl (ε/2) (half_pos hε))).exists
    have ha' := h.law _ ((r:ℝ)/τ+Lw) (hca r) (by positivity)
      (low_ramp_weight_lip (a r) w (ha r) (hlip₁ r) hwbox hwLip)
    have hb' := h.law _ ((r:ℝ)/τ+Lw) (hcb r) (by positivity)
      (low_ramp_weight_lip (b r) w (hb r) (hlip₂ r) hwbox hwLip)
    filter_upwards [Metric.tendsto_nhds.mp ha' (ε/2) (half_pos hε),
      Metric.tendsto_nhds.mp hb' (ε/2) (half_pos hε)] with k hk₁ hk₂
    have hh (i : Fin (n k)) : 0 ≤ w (p k i) :=
      (hwbox _ ⟨((h.localData k).range i).1.le,((h.localData k).range i).2.trans (by norm_num)⟩).1
    have hsum₁ := div_le_div_of_nonneg_right (sum_le_sum (s:=univ)
      (fun i _ => (hineq r (hh i)).1)) (Nat.cast_nonneg (α:=ℝ) (n k))
    have hsum₂ := div_le_div_of_nonneg_right (sum_le_sum (s:=univ)
      (fun i _ => (hineq r (hh i)).2)) (Nat.cast_nonneg (α:=ℝ) (n k))
    simp only [Real.dist_eq,abs_lt] at hr₁ hr₂ hk₁ hk₂ ⊢
    change rateAvg ((fun z => a r z*w z) ∘ p k) ≤ rateAvg (f ∘ p k) at hsum₁
    change rateAvg (f ∘ p k) ≤ rateAvg ((fun z => b r z*w z) ∘ p k) at hsum₂
    dsimp only [u]
    exact ⟨by linarith only [hr₁.1,hk₁.1,hsum₁],by linarith only [hr₂.2,hk₂.2,hsum₂]⟩
  exact hlim.const_mul (d:ℝ)

/-- Convergence of the exact cutoff mass. -/
theorem tail_low_mass_limit (h : Realization F l ν v x p) {τ : ℝ}
    (hτ : 0 < τ) (hno : ∀ᵐ ω ∂ν, (x ω).1 ≠ τ) :
    Tendsto (fun k => Field.M d (level τ (p k)) (p k)) atTop
      (𝓝 ((d:ℝ)*∫ ω, lower τ (x ω).1 ∂ν)) := by
  apply (tail_low_weight_limit h hτ hno id continuous_id zero_le_one (fun _ hz => hz)
    (fun z _ z' _ => by simp)).congr
  intro k
  change (d:ℝ)*rateAvg (lower τ ∘ p k) = _
  have he : lower τ ∘ p k = Field.low (· ∈ level τ (p k)) (p k) := by
    ext i
    simp [level,lower,Field.low]
  rw [he]
  unfold rateAvg Field.M Vacancy.mass
  ring

/-- The same cutoff transfers the second moment of the low mass. -/
theorem tail_low_square_limit (h : Realization F l ν v x p) {τ : ℝ}
    (hτ : 0 < τ) (hno : ∀ᵐ ω ∂ν, (x ω).1 ≠ τ) :
    Tendsto (fun k => avg d (fun i => (Field.low (· ∈ level τ (p k)) (p k) i)^2)) atTop
      (𝓝 ((d:ℝ)*∫ ω, (lower τ (x ω).1)^2 ∂ν)) := by
  have hLip (z : ℝ) (hz : z ∈ Set.Icc (0:ℝ) 1) (z' : ℝ) (hz' : z' ∈ Set.Icc (0:ℝ) 1) :
      |z^2-z'^2| ≤ 2*|z-z'| := by
    rw [show z^2-z'^2 = (z+z')*(z-z') by ring,abs_mul,abs_of_nonneg (add_nonneg hz.1 hz'.1)]
    exact mul_le_mul_of_nonneg_right (by linarith [hz.2,hz'.2]) (abs_nonneg _)
  have hh := tail_low_weight_limit h hτ hno (fun z => z^2) (continuous_id.pow 2)
    (by norm_num : (0:ℝ) ≤ 2) (fun z hz => ⟨sq_nonneg _,pow_le_one₀ hz.1 hz.2⟩) hLip
  have he (z : ℝ) : (if τ < z then 0 else z^2) = (lower τ z)^2 := by
    unfold lower
    split <;> simp
  simp_rw [he] at hh
  apply hh.congr
  intro k
  unfold rateAvg avg Transition.N
  rw [div_div_eq_mul_div,← mul_div_assoc,mul_comm (d:ℝ)]
  congr 2
  exact sum_congr rfl fun i _ => by simp [level,lower,Field.low]

private theorem exists_tail_cutoff (q : Degree d) (hx : Measurable x) :
    ∃ τ, Holds d 0.245 τ ∧ ∀ᵐ ω ∂ν, (x ω).1 ≠ τ := by
  have hn := (Measure.countable_meas_level_set_pos (μ:=ν) hx.fst).dense_compl ℝ
  have hp : 0 < power d (-0.245) := rpow_pos_of_pos q.hp _
  obtain ⟨τ, ha, hτ⟩ := hn.exists_mem_open isOpen_Ioo
    (Set.nonempty_Ioo.mpr (half_lt_self hp))
  refine ⟨τ,⟨hτ.1.le,hτ.2.le⟩,?_⟩
  apply ae_iff.mpr
  have hz : ν {ω | (x ω).1 = τ} = 0 :=
    (not_lt.mp (show ¬ 0 < ν {ω | (x ω).1 = τ} from ha)).antisymm bot_le
  simpa only [not_not] using hz

/-- The finite profile has the prescribed finest cutoff, including a
positive lower bound uniform in the graph size. -/
theorem finite_profile_at_cutoff {m : ℕ} {G : Graph m} {u : Fin m → ℝ} {τ : ℝ}
    (q : Degree d) (hs : Scale d s) (hg : Event d m G)
    (e : Supersolution G l u) (hlo : 0.999 ≤ l)
    (hθ : 0.4995 ≤ l/(1+l)) (hθ' : l/(1+l) ≤ 0.5001)
    (hu : l ≤ exp (5*log (L d)/L d)) (hh : Concentrated d l u)
    (hm : (d:ℝ)/m*totalMismatch G l u ≤ 1) (hτ : Holds d 0.245 τ) :
    let M := Field.M d (level τ u) u
    1/2 ≤ L d^2*M ∧ M ≤ 0.0002 ∧
    slope d s M (log l) ≤ 13*power d (-0.241) ∧
    |Vacancy.mass d u-(L d+log l-log M)| ≤ power d (-0.242) ∧
    avg d (fun i => (Field.low (· ∈ level τ u) u i)^2) ≤ power d (-0.489) ∧
    |M-Scene.target d l (level τ u) u| ≤ 5*power d (-0.243) := by
  have hd (t : ℝ) : Holds d t (power d (-t)) :=
    ⟨half_le_self (rpow_nonneg q.hp.le _),le_rfl⟩
  have h : Levels d (power d (-0.105)) (power d (-0.180)) (power d (-0.225)) τ :=
    ⟨hd _,hd _,hd _,hτ⟩
  have h₀ := close q hs e hθ hu hθ' hh hg.2.1
  have h₁ := second q h hs e hθ hθ' h₀ hg.2.1
  have h₂ := high_bounds q h hs e hu hh h₀ h₁
  let A := level τ u
  have ha : top u ⊆ A := level_subset (hτ.2.trans (le_trans
    (width q (by norm_num : (0.0001:ℝ) ≤ 0.245)) (by norm_num)))
  have hb : ∀ i ∉ A, u i ≤ power d (-0.245) :=
    fun i hi => (le_of_not_gt fun h' => hi (mem_filter.mpr ⟨mem_univ _,h'⟩)).trans hτ.2
  have W : Scene d G l s A u := ⟨q,hg.2.2.2.2,hs,e,hm,hθ,hθ',hlo,h₀,h₂,
    h₁.2.2.1,ha,hb,hg.2.2.1,hg.2.2.2.1⟩
  have hpos : 1/2 ≤ L d^2 * Field.M d A u := by
    linarith only [W.target_lower,mul_le_mul_of_nonneg_left
      (abs_le.mp W.matching).1 (sq_nonneg (L d)),
      q.decay (by decide : 2 ≤ 22) (by norm_num : (0.0001:ℝ) ≤ 0.243)]
  obtain ⟨hslope,hocc⟩ := W.finite_profile h₁.2.2.2.1
  exact ⟨hpos,W.small_mass.2,hslope,hocc,W.m_square,W.matching⟩

theorem Realization.tail_mass_split (h : Realization F l ν v x p) (τ : ℝ) :
    (d:ℝ)*(ν {ω | ω v = true}).toReal =
      (d:ℝ)*(∫ ω, upper τ (x ω).1 ∂ν)+(d:ℝ)*(∫ ω, lower τ (x ω).1 ∂ν) := by
  have hl := (h.localData 0).activity
  have hb₀ : ∀ᵐ ω ∂ν, 0 ≤ (x ω).1 ∧ (x ω).1 ≤ 1 := by
    have hθ₀ : l/(1+l) ≤ 1 := (div_le_iff₀ (by positivity)).mpr (by linarith)
    filter_upwards [h.aligned] with ω hh
    exact ⟨(hh.equation hl).1.le,(hh.equation hl).2.1.trans hθ₀⟩
  have hset := measurableSet_lt (measurable_const (a:=τ)) h.measurable.fst
  have hmeas₁ : Measurable (fun ω => upper τ (x ω).1) :=
    h.measurable.fst.ite hset measurable_const
  have hmeas₂ : Measurable (fun ω => lower τ (x ω).1) :=
    measurable_const.ite hset h.measurable.fst
  have hI₁ : Integrable (fun ω => upper τ (x ω).1) ν := by
    apply (integrable_const (μ:=ν) (1:ℝ)).mono' hmeas₁.aestronglyMeasurable
    filter_upwards [hb₀] with ω hw
    unfold upper
    split
    · simpa only [Real.norm_eq_abs,abs_of_nonneg hw.1] using hw.2
    · simp
  have hI₂ : Integrable (fun ω => lower τ (x ω).1) ν := by
    apply (integrable_const (μ:=ν) (1:ℝ)).mono' hmeas₂.aestronglyMeasurable
    filter_upwards [hb₀] with ω hw
    unfold lower
    split
    · simp
    · simpa only [Real.norm_eq_abs,abs_of_nonneg hw.1] using hw.2
  rw [← h.occupancy,← mul_add,← integral_add hI₁ hI₂]
  congr 1
  apply integral_congr_ae
  exact Eventually.of_forall fun ω => by
    by_cases hlt : τ < (x ω).1 <;> simp [lower,upper,hlt]

/-- The refined profile on the actual posterior star. The same low
occupation mass occurs in both empirical conclusions, with the
finite-field error constants retained by taking the limit. -/
theorem Realization.tail_profile_at_cutoff (h : Realization F l ν v x p)
    (q : Degree d) (hs : Scale d s) (hg : ∀ᶠ k in atTop, Event d (n k) (F k))
    (hlo : 0.999 ≤ l) (hθ : 0.4995 ≤ l/(1+l)) (hθ' : l/(1+l) ≤ 0.5001)
    (hu : l ≤ exp (5*log (L d)/L d)) {τ : ℝ} (hτ : Holds d 0.245 τ)
    (hno : ∀ᵐ ω ∂ν, (x ω).1 ≠ τ) :
    let M := (d:ℝ)*∫ ω, lower τ (x ω).1 ∂ν
    let B := (d:ℝ)*∫ ω, upper τ (x ω).1 ∂ν
    0 < M ∧ M ≤ 0.0002 ∧ slope d s M (log l) ≤ 13*power d (-0.241) ∧
      |(d:ℝ)*(ν {ω | ω v = true}).toReal-(L d+log l-log M)| ≤ power d (-0.242) ∧
      (d:ℝ)*∫ ω, (lower τ (x ω).1)^2 ∂ν ≤ power d (-0.489) ∧
      |M-l*exp (-M)*((d:ℝ)*exp (-B))| ≤ 5*power d (-0.243) := by
  intro M B
  have hτ₀ : 0 < τ := (half_pos (rpow_pos_of_pos q.hp _)).trans_le hτ.1
  have hm := tail_low_mass_limit h hτ₀ hno
  have hv := h.vanish.const_mul (d:ℝ)
  rw [mul_zero] at hv
  have hfin : ∀ᶠ k in atTop,
      let m := Field.M d (level τ (p k)) (p k)
      1/2 ≤ L d^2*m ∧ m ≤ 0.0002 ∧
      slope d s m (log l) ≤ 13*power d (-0.241) ∧
      |Vacancy.mass d (p k)-(L d+log l-log m)| ≤ power d (-0.242) ∧
      avg d (fun i => (Field.low (· ∈ level τ (p k)) (p k) i)^2) ≤ power d (-0.489) ∧
      |m-Scene.target d l (level τ (p k)) (p k)| ≤ 5*power d (-0.243) := by
    filter_upwards [hg,h.high,hv.eventually (gt_mem_nhds zero_lt_one)] with k hkg hkh hvk
    apply finite_profile_at_cutoff q hs hkg (h.localData k) hlo hθ hθ' hu hkh _ hτ
    exact (by simpa only [mul_div_assoc, div_mul_eq_mul_div] using hvk.le)
  have hM : 0 < M := by
    have h₀ := ge_of_tendsto (hm.const_mul (L d^2)) (hfin.mono fun _ hk => hk.1)
    exact pos_of_mul_pos_right (half_pos one_pos |>.trans_le h₀) (sq_nonneg _)
  have hlm := hm.log hM.ne'
  have hslope : Tendsto (fun k => slope d s (Field.M d (level τ (p k)) (p k)) (log l))
      atTop (𝓝 (slope d s M (log l))) := by
    have hc : Continuous (Transition.h : ℝ → ℝ) := by
      unfold Transition.h
      exact continuous_exp.div (continuous_const.add continuous_exp) fun _ => by positivity
    have hh := (hc.tendsto (log l-M)).comp (hm.const_sub (log l))
    exact ((((hlm.const_sub (L d)).add_const (log l)).sub hm).sub (hh.const_mul s))
  have hB : Tendsto (fun k => Field.B d (level τ (p k)) (p k)) atTop (𝓝 B) := by
    have he : (d:ℝ)*(ν {ω | ω v = true}).toReal-M = B := by
      rw [Realization.tail_mass_split h τ]
      change B+M-M = B
      ring
    have hh := h.mass.sub hm
    rw [he] at hh
    apply hh.congr
    intro k
    rw [Field.mass_split d (level τ (p k)) (p k)]
    ring
  have hbell : Tendsto (fun k => Real.exp (-Field.B d (level τ (p k)) (p k))) atTop
      (𝓝 (Real.exp (-B))) := (continuous_exp.tendsto _).comp hB.neg
  have hmell : Tendsto (fun k => Real.exp (-Field.M d (level τ (p k)) (p k))) atTop
      (𝓝 (Real.exp (-M))) := (continuous_exp.tendsto _).comp hm.neg
  have htarget := (hmell.const_mul l).mul (hbell.const_mul (d:ℝ))
  exact ⟨hM,le_of_tendsto hm (hfin.mono fun _ hk => hk.2.1),
    le_of_tendsto hslope (hfin.mono fun _ hk => hk.2.2.1),
    le_of_tendsto ((h.mass.sub (hlm.const_sub (L d+log l))).abs) (hfin.mono fun _ hk => hk.2.2.2.1),
    le_of_tendsto (tail_low_square_limit h hτ₀ hno) (hfin.mono fun _ hk => hk.2.2.2.2.1),
    le_of_tendsto (hm.sub htarget).abs (hfin.mono fun _ hk => hk.2.2.2.2.2)⟩

/-- The refined witness is the actual low occupation mass at a nonatom
cutoff in the prescribed interval. -/
def ExactTailProfile (d : ℕ) (T : SimpleGraph V) (v : V)
    (ν : Measure (V → Bool)) (s l : ℝ) : Prop :=
  ∃ (N : V → Fin d → V) (p : (V → Bool) → ℝ) (τ₅ : ℝ),
    TreePorts T N ∧ TailPosterior N ν v p ∧ Holds d 0.245 τ₅ ∧
    (∀ᵐ ω ∂ν, p ω ≠ τ₅) ∧
    let B := (d:ℝ)*∫ ω, upper τ₅ (p ω) ∂ν
    let M := (d:ℝ)*∫ ω, lower τ₅ (p ω) ∂ν
    0 < M ∧ M ≤ 0.0002 ∧ slope d s M (log l) ≤ 13*power d (-0.241) ∧
      |(d:ℝ)*(ν {ω | ω v = true}).toReal-(L d+log l-log M)| ≤ power d (-0.242) ∧
      |log M-(log l+L d-B-M)| ≤ power d (-0.242) ∧
      (d:ℝ)*∫ ω, (lower τ₅ (p ω))^2 ∂ν ≤ power d (-0.489)

def ExactTailRefinement (d : ℕ) : Prop :=
  GraphSequenceProperty d (Event d) (fun T v ν l =>
    l ≤ exp (5*log (L d)/L d) → ∀ s, Scale d s →
      ¬TreeMarkovLaw T d ν l → 0.999 ≤ l ∧ ExactTailProfile d T v ν s l)

theorem exact_tail_refinement (q : Degree d) (r : Regime d) :
    ExactTailRefinement d := by
  intro V _ T v ht hreg m F hg σ c ν hν ha l hlow hG hu s hs hne
  letI := hν
  obtain ⟨hl₀,hθ,hθ',ψ,x,p,hψ,hp,N,φ,hN,hφ,hlim⟩ :=
    tree r ht hreg (hg.mono fun _ hk => hk.1) ha hlow hu hG hne
  obtain ⟨τ,hτ,hno⟩ := exists_tail_cutoff (ν:=ν) q hp.measurable
  have hprof := Realization.tail_profile_at_cutoff hp q hs (hψ.eventually hg)
    hl₀ hθ hθ' hu hτ hno
  have hl : 0 < l := by linarith
  obtain ⟨a⟩ := hN.forward
  have hb := (hN.gibbs_iff.mp hG).balls (treeShape_of_isAcyclic hN a ht.2) hl.le
  obtain ⟨hpost,heq⟩ := hb.tail v hφ (x:=x) (by
    filter_upwards [hlim] with ω hw
    exact hw.congr fun k => (hb.field v (φ k) ω).symm)
  refine ⟨hl₀,N,tailField N v l φ,τ,hN,hpost,hτ,?_,?_⟩
  · filter_upwards [heq,hno] with ω hω hh
    simpa only [hω] using hh
  · rw [integral_congr_ae (heq.mono fun _ hw => congrArg (lower τ) hw),
      integral_congr_ae (heq.mono fun _ hw => congrArg (upper τ) hw),
      integral_congr_ae (heq.mono fun _ hw => congrArg (fun z => (lower τ z)^2) hw)]
    obtain ⟨hM,hM',hsg,hocc,hquad,_⟩ := hprof
    refine ⟨hM,hM',hsg,hocc,?_,hquad⟩
    rw [Realization.tail_mass_split hp τ] at hocc
    convert hocc using 1 <;> ring

def RefinedEmpiricalTail : Prop :=
  ∀ᶠ d : ℕ in atTop, WithHighProbabilityDegree d (Event d) ∧ ExactTailRefinement d

theorem refined_empirical_tail_proved : RefinedEmpiricalTail := by
  filter_upwards [degree_large,regime_eventually,event_whp] with d hd hr he
  exact ⟨he,exact_tail_refinement hd hr⟩

end
end Transition.Field.Fine.Refined

#print axioms Transition.Field.Fine.Refined.tail_low_mass_limit
#print axioms Transition.Field.Fine.Refined.tail_low_square_limit
#print axioms Transition.Field.Fine.Refined.finite_profile_at_cutoff
#print axioms Transition.Field.Fine.Refined.Realization.tail_profile_at_cutoff
#print axioms Transition.Field.Fine.Refined.refined_empirical_tail_proved
