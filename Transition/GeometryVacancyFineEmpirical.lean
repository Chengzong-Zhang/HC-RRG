import Transition.GeometryVacancyFineConcentration
namespace Transition.Field.Fine
noncomputable section
open Real P8Hardcore Finset Classical Filter Vacancy
variable {n d : ℕ} {G : Graph n} {S T : Finset (Fin n)}
variable {l s θ : ℝ} {p : Fin n → ℝ} {H : Finset (Fin n)}
open Band MeasureTheory
open scoped Topology
variable {q : ℝ} {V : Type} {N' : V → Fin d → V} {v : V}
  {ν : Measure (V → Bool)} [IsProbabilityMeasure ν]
  {m : ℕ → ℕ} {F : ∀ k, Graph (m k)} {p' : ∀ k, Fin (m k) → ℝ}
  {x : (V → Bool) → Band.Star d}
variable {σ : ∀ k, Fin (m k) → Bool}
  {c : ∀ k, RandomCover N' v (F k) (σ k)}
  {b : Forward N'} {hl : 0 ≤ l}

def Event (d n : ℕ) (G : Graph n) :=
  FieldEvent d n G ∧ Focus d n G ∧ SaturationEvent d n G

theorem event_whp : ∀ᶠ d in atTop, WithHighProbabilityDegree d (Event d) := by
  filter_upwards [field_event_whp,focus_whp,saturated_whp] with d hd hf hs
  exact joint_event hd (joint_event hf hs)

structure Realization (F : ∀ k, Graph (m k)) (l : ℝ) (ν : Measure (V → Bool)) (v : V)
    (x : (V → Bool) → Band.Star d) (p : ∀ k, Fin (m k) → ℝ) : Prop where
  measurable : Measurable x
  aligned : ∀ᵐ ω ∂ν, Aligned l (x ω)
  occupancy : (∫ ω, (x ω).1 ∂ν) = (ν {ω | ω v = true}).toReal
  law : ProjectLaw p ν x
  localData : ∀ k, Supersolution (F k) l (p k)
  vanish : Tendsto (fun k => totalMismatch (F k) l (p k)/(m k:ℝ)) atTop (𝓝 0)
  mass : Tendsto (fun k => Vacancy.mass d (p k)) atTop (𝓝 (d*(ν {ω | ω v = true}).toReal))
  high : ∀ᶠ k in atTop, Concentrated d l (p k)

/-- Approximate graph fields from a nonhomogeneous empirical law.
All tail coordinates come from one common shell subsequence. -/
theorem realize (hd : 0 < d) (a : Anchor d l q)
    (hg : ∀ᶠ k in atTop, Event d (m k) (F k))
    (ha : CoverLimit N' v c ν id) (h : GibbsBalls b ν l hl)
    (hc : ¬RootConstant N' v ν l q)
    (hθ : 0.4995 ≤ l/(1+l)) (hu : l/(1+l) ≤ 0.5001) :
    ∃ (ψ : ℕ → ℕ) (x : (V → Bool) → Band.Star d) (p : ∀ k, Fin (m (ψ k)) → ℝ),
      Tendsto ψ atTop atTop ∧ Realization (m:=m ∘ ψ) (fun k => F (ψ k)) l ν v x p ∧
      ∃ φ : ℕ → ℕ, StrictMono φ ∧
        ∀ᵐ ω ∂ν, Tendsto (fun k => msgStar N' v ω l (2*φ k+2)) atTop (𝓝 (x ω)) := by
  let B := h.balls v
  obtain ⟨x,φ,hx,hφ,hsub⟩ := B.shell.subsequence
  have hh := B.shell.occupancy (φ:=fun k => 2*φ k) (x:=x) (hsub.mono fun _ h₀ => h₀.1)
  have hlim : ∀ᵐ ω ∂ν, Tendsto (fun k => msgStar N' v ω l (2*φ k+2)) atTop (𝓝 (x ω)) :=
    hsub.mono fun ω hw => hw.1.congr (fun k => h.field v (φ k) ω)
  have he : ∀ᵐ ω ∂ν, Aligned l (x ω) := by
    filter_upwards [hsub] with ω hw
    exact (aligned_closed d l).mem_of_tendsto hw.2
      (Eventually.of_forall fun _ => B.aligned hd a.hl _ _)
  have hv : 0 < ∫ ω, ((x ω).1-q)^2 ∂ν := by
    refine lt_of_le_of_ne (integral_nonneg (fun _ => sq_nonneg _)) ?_
    intro hz
    have hi : Integrable (fun ω => ((x ω).1-q)^2) ν := by
      refine (integrable_const (μ:=ν) (1:ℝ)).mono'
        ((hx.fst.sub measurable_const).pow_const 2).aestronglyMeasurable ?_
      filter_upwards [he] with ω hw
      have e := hw.equation a.hl
      rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _),← sq_abs]
      exact pow_le_one₀ (abs_nonneg _) (abs_le.mpr
        ⟨by linarith [a.low,e.1],by linarith [a.ref.1,a.theta.2,e.2.1]⟩)
    have h₀ := (integral_eq_zero_iff_of_nonneg (fun _ => sq_nonneg _) hi).mp hz.symm
    refine hc ⟨φ,hφ,?_⟩
    filter_upwards [h₀,hlim] with ω hw ht
    have hq : (x ω).1=q := sub_eq_zero.mp (sq_eq_zero_iff.mp hw)
    rw [← hq]
    exact ht.fst_nhds
  obtain ⟨ψ,hψ,hp⟩ := pair_limit a b.rev ha hlim he
  have hg' := hψ.eventually hg
  obtain ⟨h₁,h₂,h₃⟩ := law hp a (hg'.mono fun _ hk => hk.1.2) (fun k => msg_theta _ hl _ _)
  have h₄ := concentrate h₁ a.ref hv h₂ (hg'.mono fun _ hk => hk.2.1) h₃ hθ hu
  have ho := hh.trans (h.occupancy v)
  exact ⟨ψ,x,_,hψ,⟨hx,he,ho,h₁,h₂,h₃,by rw [← ho]; exact mass_law h₁,h₄⟩,φ,hφ,hlim⟩

end
end Transition.Field.Fine
#print axioms Transition.Field.Fine.realize
