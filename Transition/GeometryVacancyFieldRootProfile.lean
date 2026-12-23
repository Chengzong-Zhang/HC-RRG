import Transition.GeometryVacancyFieldPairProfile
import Transition.RateGibbsBand
namespace Transition.Field
noncomputable section
open Real P8Hardcore Finset Classical Filter Vacancy
variable {C l β : ℝ} {n d : ℕ} {G : Graph n} {H : Finset (Fin n)} {p : Fin n → ℝ}

open Band MeasureTheory
open scoped Topology
variable {q : ℝ} {V : Type} {N : V → Fin d → V} {v : V}
variable {ν : Measure (V → Bool)} [IsProbabilityMeasure ν]
  {m : ℕ → ℕ} {F : ∀ k, Graph (m k)} {s : ∀ k, Fin (m k) → Bool}
  {c : ∀ k, RandomCover N v (F k) (s k)}
  {x : (V → Bool) → Star d} {R : ℕ → ℕ}
variable {t : ℝ} {b : Forward N} {hl : 0 ≤ l}

def RootConstant (N : V → Fin d → V) (v : V) (ν : Measure (V → Bool)) (l q : ℝ) :=
  ∃ φ : ℕ → ℕ, StrictMono φ ∧
    ∀ᵐ ω ∂ν, Tendsto (fun k => rootMsg N ω l (2*φ k+2) v) atTop (𝓝 q)

def FieldEvent (d n : ℕ) (G : Graph n) :=
  Robust d n G ∧ ∀ i, (G.neighborSet i).ncard = d

theorem root_profile (hd : 0 < d) (a : Anchor d l q) (hs : Scale d t)
    (hg : ∀ᶠ k in atTop, FieldEvent d (m k) (F k))
    (ha : CoverLimit N v c ν id) (h : GibbsBalls b ν l hl) :
    RootConstant N v ν l q ∨
      HasProfile d t (log l) (d*(ν {ω | ω v = true}).toReal)
        (power d (-2*(jointKappa 1000/10))) := by
  let B := h.balls v
  obtain ⟨x,φ,hx,hφ,hsub⟩ := B.shell.subsequence
  have hh := B.shell.occupancy (φ:=fun k => 2*φ k) (x:=x) (hsub.mono fun _ h₀ => h₀.1)
  have hlim : ∀ᵐ ω ∂ν, Tendsto (fun k => msgStar N v ω l (2*φ k+2)) atTop (𝓝 (x ω)) :=
    hsub.mono fun ω hw => hw.1.congr (fun k => h.field v (φ k) ω)
  have he : ∀ᵐ ω ∂ν, Aligned l (x ω) := by
    filter_upwards [hsub] with ω hw
    exact (aligned_closed d l).mem_of_tendsto hw.2
      (Eventually.of_forall fun _ => B.aligned hd a.hl _ _)
  obtain ⟨ψ,hψ,hp⟩ := pair_limit a b.rev ha hlim he
  rcases hp.profile a hs (hψ.eventually hg) (fun k => msg_theta _ hl _ _) with h₁|h₁
  · left
    have hi : Integrable (fun ω => ((x ω).1-q)^2) ν := by
      refine (integrable_const (μ:=ν) (1:ℝ)).mono'
        ((hx.fst.sub measurable_const).pow_const 2).aestronglyMeasurable ?_
      filter_upwards [he] with ω hw
      have e := hw.equation a.hl
      rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _),← sq_abs]
      exact pow_le_one₀ (abs_nonneg _) (abs_le.mpr
        ⟨by linarith [a.low,e.1],by linarith [a.ref.1,a.theta.2,e.2.1]⟩)
    have hz := (integral_eq_zero_iff_of_nonneg (fun _ => sq_nonneg _) hi).mp h₁
    refine ⟨φ,hφ,?_⟩
    filter_upwards [hz,hlim] with ω hw ht
    have hq : (x ω).1=q := sub_eq_zero.mp (sq_eq_zero_iff.mp hw)
    rw [← hq]
    exact (continuous_fst.tendsto _).comp ht
  · right
    rw [← h.occupancy v,← hh]
    exact h₁

end
end Transition.Field
#print axioms Transition.Field.root_profile

