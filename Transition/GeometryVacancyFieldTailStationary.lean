import Transition.GeometryVacancyFieldTailGlobal
import Transition.GeometryVacancyFineRamp

namespace Transition.Band
noncomputable section
open Filter Classical MeasureTheory Real Finset P8Hardcore
open scoped Topology

variable {V : Type} {d n : ℕ} {N : V → Fin d → V} {v : V}
  {G : Graph n} {s : Fin n → Bool}
  {m : ℕ → ℕ} {F : ∀ k, Graph (m k)} {σ : ∀ k, Fin (m k) → Bool}
  {c : ∀ k, RandomCover N v (F k) (σ k)}
  {ν : Measure (V → Bool)} [IsProbabilityMeasure ν]

def starDrift {d : ℕ} (f : ℝ → ℝ) (x : Star d) := (∑ j, f (x.2 j)) - d*f x.1

private theorem starDrift_bound {f : ℝ → ℝ} {x : Star d}
    (hf : ∀ z, 0 ≤ f z ∧ f z ≤ 1) : |starDrift f x| ≤ d := by
  have hsum : (∑ j, f (x.2 j)) ≤ d := by
    simpa using sum_le_sum (s:=univ) (fun j (_ : j ∈ univ) => (hf (x.2 j)).2)
  have hs : 0 ≤ ∑ j, f (x.2 j) := sum_nonneg (fun j _ => (hf (x.2 j)).1)
  have hroot : 0 ≤ (d:ℝ)*f x.1 := mul_nonneg (Nat.cast_nonneg _) (hf _).1
  have hroot' := mul_le_mul_of_nonneg_left (hf x.1).2 (Nat.cast_nonneg (α:=ℝ) d)
  unfold starDrift
  exact abs_le.mpr ⟨by linarith,by linarith⟩

private theorem rateAvg_drift (hreg : ∀ i, (G.neighborSet i).ncard = d) (f : Fin n → ℝ) :
    rateAvg (fun i => rateAdj G f i-d*f i) = 0 := by
  have hs : (∑ i, rateAdj G f i) = d*(∑ i, f i) := by
    unfold rateAdj
    simp only [adjacencyEntry,ite_mul,one_mul,zero_mul]
    rw [sum_comm,mul_sum]
    refine sum_congr rfl fun i _ => ?_
    simp only [G.adj_comm _ i,← sum_filter,sum_const,nsmul_eq_mul]
    change ((Field.neighbors G i).card:ℝ)*f i = d*f i
    rw [Field.row_size hreg i]
  simp [rateAvg,sum_sub_distrib,← mul_sum,hs]

private theorem RandomCover.drift_mean (a : RandomCover N v G s)
    (rev : ∀ v j, ∃ k, N (N v j) k = v)
    (hreg : ∀ i, (G.neighborSet i).ncard = d) (l : ℝ) (k : ℕ) (f : ℝ → ℝ) :
    P8Hardcore.mean (a.freq (supportStar N v k)) (starDrift f ∘ starFrom N v l k) = 0 := by
  letI := a.space
  letI := a.prob
  have he (g : Fin n → ℝ) : rateAvg g = ∫ w, g (a.proj w v) ∂a.law := by
    rw [← finite_integral a.law (fun w => a.proj w v) a.measurable g]
    simp only [P8Hardcore.mean,a.uniform,rateAvg,← mul_sum,one_div,div_eq_mul_inv,mul_comm,mul_one,← sum_mul]
  unfold RandomCover.freq
  rw [← rateAvg_drift hreg (f ∘ fieldMsg G s l k),he]
  rw [finite_integral a.law _ (a.cylinder _)]
  apply integral_congr_ae
  filter_upwards [a.cover] with w hw
  simp only [Function.comp_apply,star_read,starDrift,msgStar,hw.root rev]
  exact congrArg (fun q => q-d*f (fieldMsg G s l k (a.proj w v))) (hw.sum v (f ∘ fieldMsg G s l k))

private theorem CoverLimit.drift_integral (h : CoverLimit N v c ν id)
    (rev : ∀ v j, ∃ k, N (N v j) k = v)
    (hreg : ∀ᶠ k in atTop, ∀ i, ((F k).neighborSet i).ncard = d)
    (l : ℝ) (r : ℕ) (f : ℝ → ℝ) :
    (∫ ω, starDrift f (msgStar N v ω l r) ∂ν) = 0 := by
  let S := supportStar N v r
  let g := starDrift f ∘ starFrom N v l r
  have ht := h.converges S
  have hm := tendsto_finset_sum univ fun i _ => (tendsto_pi_nhds.mp ht i).mul_const (g i)
  have hi := finite_integral ν _ (h.measurable S) g
  unfold P8Hardcore.mean at hi
  simp only [Function.comp_apply,id_eq,g,S,star_read] at hi
  have hzero : Tendsto (fun k => P8Hardcore.mean ((c k).freq S) g) atTop (𝓝 (0:ℝ)) :=
    tendsto_const_nhds.congr' (hreg.mono fun k hk => ((c k).drift_mean rev hk l r f).symm)
  rw [← hi]
  exact tendsto_nhds_unique hm hzero

/-- Rerooting to a uniformly chosen neighbor preserves the single-site law
of the tail field of an empirical Gibbs limit. The bounded tests here are
continuous, with the indicator derived below by monotone approximation. -/
theorem CoverLimit.tail_drift (h : CoverLimit N v c ν id)
    (rev : ∀ v j, ∃ k, N (N v j) k = v)
    (hreg : ∀ᶠ k in atTop, ∀ i, ((F k).neighborSet i).ncard = d)
    {l : ℝ} {R : ℕ → ℕ} {x : (V → Bool) → Star d}
    (hlim : ∀ᵐ ω ∂ν, Tendsto (fun r => msgStar N v ω l (R r)) atTop (𝓝 (x ω)))
    (f : ℝ → ℝ) (hf : Continuous f) (hf' : ∀ z, 0 ≤ f z ∧ f z ≤ 1) :
    (∫ ω, starDrift f (x ω) ∂ν) = 0 := by
  have hc : Continuous (starDrift (d:=d) f) := by unfold starDrift; fun_prop
  have hm (r : ℕ) : Measurable (fun ω : V → Bool => msgStar N v ω l (R r)) := by
    simp_rw [← star_read]
    exact (measurable_of_countable (starFrom N v l (R r))).comp (
      measurable_pi_lambda _ (fun j => measurable_pi_apply j.val))
  have ht : Tendsto (fun r => ∫ ω, starDrift f (msgStar N v ω l (R r)) ∂ν) atTop
      (𝓝 (∫ ω, starDrift f (x ω) ∂ν)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => (d:ℝ))
      (fun r => (hc.measurable.comp (hm r)).aestronglyMeasurable) (integrable_const _) ?_ ?_
    · intro r
      exact Eventually.of_forall fun ω => by rw [Real.norm_eq_abs]; exact starDrift_bound hf'
    · filter_upwards [hlim] with ω hw
      exact (hc.tendsto _).comp hw
  exact tendsto_nhds_unique ht (tendsto_const_nhds.congr fun r => (h.drift_integral rev hreg l (R r) f).symm)

/-- Indicator form of the same identity, including thresholds at atoms. -/
theorem CoverLimit.tail_count (h : CoverLimit N v c ν id)
    (rev : ∀ v j, ∃ k, N (N v j) k = v)
    (hreg : ∀ᶠ k in atTop, ∀ i, ((F k).neighborSet i).ncard = d)
    {l τ : ℝ} {R : ℕ → ℕ} {x : (V → Bool) → Star d} (hx : Measurable x)
    (hlim : ∀ᵐ ω ∂ν, Tendsto (fun r => msgStar N v ω l (R r)) atTop (𝓝 (x ω)))
    (hτ : 0 < τ) :
    (∫ ω, starDrift (fun z => if τ < z then 1 else 0) (x ω) ∂ν) = 0 := by
  let f := Field.Fine.ramp τ 0
  have hf (r : ℕ) : Continuous (f r) := by unfold f Field.Fine.ramp; fun_prop
  have ht : Tendsto (fun r => ∫ ω, starDrift (f r) (x ω) ∂ν) atTop
      (𝓝 (∫ ω, starDrift (fun z => if τ < z then 1 else 0) (x ω) ∂ν)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => (d:ℝ)) ?_ (integrable_const _) ?_ ?_
    · intro r
      have hc : Continuous (starDrift (d:=d) (f r)) := by unfold starDrift; fun_prop
      exact (hc.measurable.comp hx).aestronglyMeasurable
    · intro r
      exact Eventually.of_forall fun ω => by
        rw [Real.norm_eq_abs]
        exact starDrift_bound (Field.Fine.ramp_unit τ 0 r)
    · apply Eventually.of_forall
      intro ω
      exact (tendsto_finset_sum univ fun j _ => Field.Fine.ramp_limit hτ le_rfl ((x ω).2 j)).sub
        ((Field.Fine.ramp_limit hτ le_rfl (x ω).1).const_mul (d:ℝ))
  exact tendsto_nhds_unique ht (tendsto_const_nhds.congr fun r =>
    (h.tail_drift rev hreg hlim (f r) (hf r) (Field.Fine.ramp_unit τ 0 r)).symm)

end
end Transition.Band
#print axioms Transition.Band.CoverLimit.tail_count
