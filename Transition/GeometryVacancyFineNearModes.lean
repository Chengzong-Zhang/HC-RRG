import Transition.GeometryVacancyFineNearTheorem
import Transition.BarrierRate
namespace Transition.Field.Fine.Refined

noncomputable section
open Real P8Hardcore Finset Classical Filter Vacancy Band MeasureTheory
open scoped Topology
variable {V : Type} {d : ℕ} {N : V → Fin d → V} {a : Forward N} {v : V}
  {l B : ℝ} {z : ℕ → ℝ} {ν : Measure (V → Bool)} [IsProbabilityMeasure ν]
  {n : ℕ → ℕ} {G : ∀ k, SimpleGraph (Fin (n k))}
  {σ : ∀ k, Fin (n k) → Bool} {c : ∀ k, RandomCover N v (G k) (σ k)}
  {b s t : ℝ}

theorem reference_ceiling (q : Degree d) (hl : 0 < l) (hu : l ≤ 1.05)
    {x : ℝ} (h : Reference d l x) : d*x ≤ L d := by
  by_contra! hh
  have h₁ := phi_lower h.1.le h.1.le (by linarith only [h.2.1] : x+x < 1)
  have h₂ : d*x ≤ Field.z l x :=
    (mul_le_mul_of_nonneg_left h₁ q.hp.le).trans_eq h.2.2.symm
  have h₃ : l*(1-x)/x ≤ d := (div_le_iff₀ h.1).mpr
    (by linarith only [hu,hh,q.hL,mul_pos hl h.1])
  have h₄ := log_le_log (div_pos (mul_pos hl (by linarith only [h.2.1] : 0 < 1-x)) h.1) h₃
  exact not_le.mpr hh (h₂.trans h₄)

omit [IsProbabilityMeasure ν] in
theorem homogeneous_ceiling (q : Degree d) (hl : 0 < l) (hu : l ≤ 1.05)
    (hh : Homogeneous a v ν l) : d*(ν {ω | ω v = true}).toReal ≤ L d := by
  obtain ⟨x,hx,hh'⟩ := hh
  rw [(hh' v ⟨0,by simp [Band.radius]⟩).1]
  exact reference_ceiling q hl hu hx

theorem refined_nonhomogeneous (q : Degree d) (r : Regime d) (hs : Scale d s)
    (ht : TreeShape a) (ha : CoverLimit N v c ν id) (hG : Gibbs N ν l)
    (hg : ∀ᶠ k in atTop, Refined.Event d (n k) (G k)) (hl : 1 ≤ l)
    (hu : l ≤ exp (5*log (L d)/L d)) (hne : ¬Homogeneous a v ν l) :
    profileWitness d s (log l) (power d (-0.2405)) (d*(ν {ω | ω v = true}).toReal) := by
  obtain ⟨⟨α,w⟩,_,_,_,hmax⟩ := r
  have hl' := zero_lt_one.trans_le hl
  obtain ⟨hu',hθ⟩ := hmax _ hl' hu
  obtain ⟨x,hx⟩ := reference_exists q.pos hl'
  have h₂ : 0.4995 ≤ l/(1+l) := (le_div_iff₀ (by positivity)).mpr (by linarith)
  have hball := hG.balls ht hl'.le
  have hnc : ¬RootConstant N v ν l x := fun hh => hne
    (homogeneous ha hball ht (hg.mono fun _ hk => hk.1.1.2) hx hh)
  obtain ⟨ψ,y,p,hψ,hp,_⟩ := realize q.pos (anchor w hl' hu' hx) (hg.mono fun _ hk => hk.1)
    ha hball hnc h₂ hθ
  have h₄ := hp.vanish.const_mul (d:ℝ)
  rw [mul_zero] at h₄
  have h₅ := Metric.tendsto_nhds.mp hp.mass (power d (-0.242)) (rpow_pos_of_pos q.hp _)
  obtain ⟨k,hk,hm,hh,ha'⟩ := ((hψ.eventually hg).and
    ((h₄.eventually (gt_mem_nhds zero_lt_one)).and (hp.high.and h₅))).exists
  have h₆ : (d:ℝ)/n (ψ k)*totalMismatch (G (ψ k)) l (p k) ≤ 1 := by
    refine le_trans (le_of_eq ?_) hm.le
    simp only [Function.comp_apply]
    ring
  rw [Real.dist_eq] at ha'
  obtain ⟨M,hM,hM',h₁,h₃⟩ := approximate q hs hk (hp.localData k) (by linarith) h₂ hθ hu hh h₆ ha'.le
  refine ⟨M,⟨hM,hM'.trans (by norm_num)⟩,h₁.trans ?_,h₃.trans ?_⟩
  · simpa using q.absorb (by decide : 0 ≤ 22) (by norm_num : (13:ℝ) ≤ 1000000000)
      (by norm_num : (0.0001:ℝ) ≤ 0.241-0.2405)
  · simpa using q.absorb (by decide : 0 ≤ 22) (by norm_num : (2:ℝ) ≤ 1000000000)
      (by norm_num : (0.0001:ℝ) ≤ 0.242-0.2405)

end
end Transition.Field.Fine.Refined
#print axioms Transition.Field.Fine.Refined.refined_nonhomogeneous
