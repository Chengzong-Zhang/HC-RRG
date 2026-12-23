import Transition.GeometryVacancyFieldTailMass
import Transition.EscapeUniform

namespace Transition.Band
noncomputable section
open Classical Filter Finset MeasureTheory Real P8Hardcore Vacancy
open scoped Topology

variable {V : Type} {d : ℕ} {N : V → Fin d → V} {v : V}
  {μ : Measure (V → Bool)} [IsProbabilityMeasure μ]
  {n : ℕ → ℕ} {G : ∀ k, Graph (n k)} {σ : ∀ k, Fin (n k) → Bool}
  {c : ∀ k, RandomCover N v (G k) (σ k)}

private theorem singleton_read_eq (ω : V → Bool) :
    readSpin ({v} : Finset V) ω = (fun _ => true) ↔ ω v = true := by
  constructor
  · intro h
    exact congrFun h ⟨v,mem_singleton_self _⟩
  · intro h
    funext i
    have hi : i.val = v := mem_singleton.mp i.property
    simpa [readSpin,hi] using h

private theorem RandomCover.root_occupancy {m : ℕ} {F : Graph m} {s : Fin m → Bool}
    (a : RandomCover N v F s) :
    a.freq {v} (fun _ => true) = ((univ.filter fun i => s i = true).card:ℝ)/m := by
  letI := a.space
  letI := a.prob
  have he : {w | s (a.proj w v) = true} =
      {w | readSpin ({v} : Finset V) (s ∘ a.proj w) = fun _ => true} := by
    ext w
    exact (singleton_read_eq (s ∘ a.proj w)).symm
  have hm : MeasurableSet {w | s (a.proj w v) = true} := he ▸ a.cylinder _ _
  have hi : (∫ w, (if s (a.proj w v) = true then (1:ℝ) else 0) ∂a.law) =
      (a.law {w | s (a.proj w v) = true}).toReal := by
    rw [show (fun w => if s (a.proj w v) = true then (1:ℝ) else 0) =
      Set.indicator {w | s (a.proj w v) = true} (fun _ => (1:ℝ)) by
        funext w
        simp [Set.indicator],
      integral_indicator hm,integral_const,Measure.real,Measure.restrict_apply_univ,smul_eq_mul,mul_one]
  unfold RandomCover.freq
  rw [← he,← hi]
  change (∫ w, (fun i => if s i = true then (1:ℝ) else 0) (a.proj w v) ∂a.law) = _
  rw [← finite_integral a.law (fun w => a.proj w v) a.measurable
    (fun i => if s i = true then (1:ℝ) else 0)]
  simp only [P8Hardcore.mean,a.uniform,← mul_sum]
  rw [← sum_boole]
  ring

/-- The single-spin cylinder gives the limiting mean of the tail posterior. -/
theorem CoverLimit.tail_occupation_upper (h : CoverLimit N v c μ id)
    {u : (V → Bool) → ℝ} (hp : TailPosterior N μ v u) {K : ℝ}
    (hb : ∀ᶠ k in atTop,
      (d:ℝ)*(((univ.filter fun i => σ k i = true).card:ℝ)/n k) ≤ K) :
    (d:ℝ)*(∫ ω, u ω ∂μ) ≤ K := by
  have hm : MeasurableSet {ω : V → Bool | ω v = true} := by
    change MeasurableSet ((fun ω : V → Bool => ω v) ⁻¹' ({true} : Set Bool))
    exact (measurable_pi_apply v) (measurableSet_singleton true)
  have he : {ω : V → Bool | readSpin ({v} : Finset V) (id ω) = fun _ => true} =
      {ω | ω v = true} := by ext ω; exact singleton_read_eq ω
  have ht := tendsto_pi_nhds.mp (h.converges ({v} : Finset V)) (fun _ => true)
  rw [he] at ht
  have hi := hp.2 (fun _ => 1) (fun _ => measurable_const) (fun _ => ⟨zero_le_one,le_rfl⟩)
  simp only [mul_one] at hi
  rw [show (fun ω : V → Bool => if ω v then (1:ℝ) else 0) =
      Set.indicator {ω | ω v = true} (fun _ => (1:ℝ)) by
        funext ω
        simp [Set.indicator],
    integral_indicator hm,integral_const,Measure.real,Measure.restrict_apply_univ,smul_eq_mul,mul_one] at hi
  rw [hi]
  apply le_of_tendsto (ht.const_mul (d:ℝ))
  filter_upwards [hb] with k hk
  rwa [(c k).root_occupancy]

/-- The established first-moment upper bound, with its scale converted
to the occupancy upper bound used in §6. -/
theorem independence_two_log_whp :
    ∀ᶠ d : ℕ in atTop, WithHighProbabilityDegree d fun n G =>
      ∀ X : State G, (X.val.card:ℝ) ≤ 2*L d*Transition.N n d := by
  filter_upwards [Relaxed.independence_upper_proved,EscapeMarks.birth_degree] with d h r
  obtain ⟨s,hs,_⟩ := scale_exists_bounds r.hd r.hL
  refine whp_pair h h ?_
  intro n _ G hn _ X
  exact (hn s hs X).trans
    (mul_le_mul_of_nonneg_right (EscapeMarks.scale_ceiling r hs) (by unfold Transition.N; positivity))

/-- The exact split and low-mass positivity in §6. -/
theorem CoverLimit.tail_occupancy_split (h : CoverLimit N v c μ id)
    {l τ β : ℝ} (r : Ready d β) (hl : 0 < l) (hτ : power d (-β)/2 ≤ τ)
    (u : V → (V → Bool) → ℝ) (hp : TailPosterior N μ v (u v))
    (ha : ∀ᵐ ω ∂μ, Aligned l (u v ω, fun j => u (N v j) ω))
    (hpos : ∀ᶠ k in atTop, 0 < n k)
    (hX : ∀ k, State (G k))
    (hs : ∀ k i, σ k i = true ↔ i ∈ (hX k).val)
    (hb : ∀ᶠ k in atTop, ((hX k).val.card:ℝ) ≤ 2*L d*Transition.N (n k) d) :
    let B := (d:ℝ)*(∫ ω, upper τ (u v ω) ∂μ)
    let M := (d:ℝ)*(∫ ω, lower τ (u v ω) ∂μ)
    let S := (d:ℝ)*(∫ ω, if τ < u v ω then 1 else 0 ∂μ)
    B+M ≤ 2*L d ∧ 0 < M ∧ M ≤ 2*L d ∧ S ≤ 4*L d*power d β := by
  intro B M S
  have hau := h.tail_occupation_upper hp (K:=2*L d) (by
    filter_upwards [hb,hpos] with k hk hnk
    have he : (univ.filter fun i => σ k i = true) = (hX k).val := by
      ext i
      simp [hs]
    rw [he,← mul_div_assoc, div_le_iff₀ (Nat.cast_pos.mpr hnk)]
    have hk' := mul_le_mul_of_nonneg_left hk r.hp.le
    convert hk' using 1
    unfold Transition.N
    field_simp [r.hp.ne'])
  let a := u v
  let uhi := fun ω => upper τ (a ω)
  let ulo := fun ω => lower τ (a ω)
  have ham : Measurable a := (hp.1 0).mono (outside_sub _) le_rfl
  have hposA : ∀ᵐ ω ∂μ, 0 < a ω ∧ a ω ≤ 1 := by
    filter_upwards [ha] with ω hw
    have h₀ := hw.equation hl
    exact ⟨h₀.1,h₀.2.1.trans ((div_le_one (by positivity)).mpr (by linarith))⟩
  have hset : MeasurableSet {ω | τ < a ω} := measurableSet_lt measurable_const ham
  have hiM : Integrable ulo μ := by
    apply (integrable_const (μ:=μ) (1:ℝ)).mono' (measurable_const.ite hset ham).aestronglyMeasurable
    filter_upwards [hposA] with ω hw
    by_cases hh : τ < a ω <;> simp [ulo,lower,hh,Real.norm_eq_abs,abs_of_pos hw.1,hw.2]
  have hiB : Integrable uhi μ := by
    apply (integrable_const (μ:=μ) (1:ℝ)).mono' (ham.ite hset measurable_const).aestronglyMeasurable
    filter_upwards [hposA] with ω hw
    by_cases hh : τ < a ω <;> simp [uhi,upper,hh,Real.norm_eq_abs,abs_of_pos hw.1,hw.2]
  have hsum : B+M = (d:ℝ)*(∫ ω, a ω ∂μ) := by
    change (d:ℝ)*(∫ ω, uhi ω ∂μ)+(d:ℝ)*(∫ ω, ulo ω ∂μ) = _
    rw [← mul_add,← integral_add hiB hiM]
    congr 1
    apply integral_congr_ae
    exact Eventually.of_forall fun ω => by by_cases hh : τ < a ω <;> simp [uhi,ulo,upper,lower,hh]
  have hBa : 0 ≤ᵐ[μ] uhi := hposA.mono fun ω hw => by
    change 0 ≤ upper τ (a ω)
    unfold upper
    split <;> linarith [hw.1]
  have hMa : 0 ≤ᵐ[μ] ulo := hposA.mono fun ω hw => by
    change 0 ≤ lower τ (a ω)
    unfold lower
    split <;> linarith [hw.1]
  have hB : 0 ≤ B := mul_nonneg r.hp.le (integral_nonneg_of_ae hBa)
  have hM : 0 ≤ M := mul_nonneg r.hp.le (integral_nonneg_of_ae hMa)
  have hBM := hsum.le.trans hau
  have hD : 0 < power d (-β) := rpow_pos_of_pos r.hp _
  have hcount : (power d (-β)/2)*S ≤ B := by
    let I := fun ω => if τ < a ω then (1:ℝ) else 0
    have hi : Integrable I μ :=
      (integrable_const (μ:=μ) (1:ℝ)).mono'
        (measurable_const.ite hset measurable_const).aestronglyMeasurable
        (Eventually.of_forall fun ω => by unfold I; split <;> norm_num)
    have hs₀ := integral_mono (hi.const_mul (power d (-β)/2)) hiB
      (show ∀ ω, power d (-β)/2*I ω ≤ uhi ω from fun ω => by
        by_cases hh : τ < a ω
        · simpa [I,uhi,upper,hh] using (hτ.trans hh.le)
        · simp [I,uhi,upper,hh])
    rw [integral_const_mul] at hs₀
    change (power d (-β)/2)*((d:ℝ)*(∫ ω, I ω ∂μ)) ≤ (d:ℝ)*(∫ ω, uhi ω ∂μ)
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left hs₀ r.hp.le
  have hpow : power d (-β)*power d β = 1 := by
    rw [power,power,← rpow_add r.hp,neg_add_cancel,rpow_zero]
  have hcard : S ≤ 4*L d*power d β := by
    have he : (power d (-β)/2)*(4*L d*power d β) = 2*L d := by
      calc
        _ = 2*L d*(power d (-β)*power d β) := by ring
        _ = _ := by rw [hpow,mul_one]
    exact le_of_mul_le_mul_left ((hcount.trans (by linarith : B ≤ 2*L d)).trans_eq he.symm)
      (half_pos hD)
  have hcard' : 4*L d*power d β < d := by
    have hh := r.allowance r.pos.le le_rfl
    have he : power d (-1+β) = power d β / d := by
      rw [power,power,add_comm,rpow_add r.hp,rpow_neg r.hp.le,rpow_one,div_eq_mul_inv]
    rw [he] at hh
    have hf := mul_le_mul_of_nonneg_right hh r.hp.le
    have hf' : 100000*L d^2*power d β ≤ tiny d β*d := by
      convert hf using 1
      field_simp [r.hp.ne']
    have hg : 4*L d ≤ 100000*L d^2 := by nlinarith [r.hL,sq_nonneg (L d-1)]
    exact (mul_le_mul_of_nonneg_right hg (rpow_nonneg r.hp.le _)).trans_lt
      (hf'.trans_lt (by simpa only [one_mul] using
        (mul_lt_mul_of_pos_right (by linarith [r.negligible] : tiny d β < 1) r.hp)))
  have hM' : 0 < M := by
    refine lt_of_le_of_ne hM fun hm => ?_
    have hz : ∫ ω, ulo ω ∂μ = 0 := by
      apply (mul_right_inj' r.hp.ne').mp
      simp only [mul_zero]
      exact hm.symm
    have he := (integral_eq_zero_iff_of_nonneg_ae hMa hiM).mp hz
    have hi : ∀ᵐ ω ∂μ, (if τ < a ω then (1:ℝ) else 0) = 1 := by
      filter_upwards [he,hposA] with ω hz' hp'
      by_cases hh : τ < a ω
      · simp [hh]
      · exact False.elim (hp'.1.ne' (by simpa [ulo,lower,hh] using hz'))
    have hS : S = d := by
      change (d:ℝ)*(∫ ω, (if τ < a ω then (1:ℝ) else 0) ∂μ) = _
      rw [integral_congr_ae hi]
      simp
    rw [hS] at hcard
    exact (not_lt_of_ge hcard) hcard'
  exact ⟨hBM,hM',by linarith,hcard⟩

end
end Transition.Band

#print axioms Transition.Band.CoverLimit.tail_occupation_upper
#print axioms Transition.Band.independence_two_log_whp
#print axioms Transition.Band.CoverLimit.tail_occupancy_split
