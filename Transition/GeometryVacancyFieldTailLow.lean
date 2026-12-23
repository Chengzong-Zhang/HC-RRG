import Transition.RateTail
import Transition.GeometryVacancyFieldLocal

namespace Transition.Band
noncomputable section
open Filter Classical MeasureTheory Real Finset
open scoped Topology

/-- The center and neighbors use the same subsequence, with the one-site posterior
at each vertex represented by balls centered at that vertex. -/
def posteriorStar {V : Type} {d : ℕ} (N : V → Fin d → V) (v : V) (l : ℝ)
    (φ : ℕ → ℕ) (ω : V → Bool) : Star d :=
  (tailField N v l φ ω, fun j => tailField N (N v j) l φ ω)

variable {V : Type} {d : ℕ} {N : V → Fin d → V} {a : Forward N} {l : ℝ} {hl : 0 ≤ l}
  {ν : Measure (V → Bool)} [IsProbabilityMeasure ν]

/-- The common-shell star really consists of tail posteriors at every coordinate. -/
theorem GibbsBalls.tail_coord (h : GibbsBalls a ν l hl) (v : V) (i : Option (Fin d))
    {φ : ℕ → ℕ} (hφ : StrictMono φ) {x : (V → Bool) → Star d}
    (ht : ∀ᵐ ω ∂ν, Tendsto (fun k => (h.balls v).field (2*φ k) ω) atTop (𝓝 (x ω))) :
    TailPosterior N ν (site N v i) (tailField N (site N v i) l φ) ∧
      tailField N (site N v i) l φ =ᵐ[ν] fun ω => coord (x ω) i := by
  let b := h.balls v
  let f := fun k ω => coord (b.field (2*φ k) ω) i
  have he (k ω) : f k ω = rootMsg N ω l (2*φ k+2) (site N v i) := by
    change coord ((h.balls v).field (2*φ k) ω) i = _
    rw [h.field]
    cases i <;> rfl
  have hr (k : ℕ) : b.exterior i (2*φ k) = outside (radius N (2*φ k+2) (site N v i)) := by
    simp only [b,GibbsBalls.balls,center,if_pos (show (2*φ k)%2 = 0 by omega)]
  have hm (k) : Measurable[outside (radius N (2*φ k+2) (site N v i))] (f k) := by
    rw [← hr]
    exact b.shell.adapted i (2*φ k)
  have ht' : ∀ᵐ ω ∂ν, Tendsto (fun k => f k ω) atTop (𝓝 (coord (x ω) i)) := by
    filter_upwards [ht] with ω hw
    cases i with
    | none => exact hw.fst_nhds
    | some j => exact (tendsto_pi_nhds.mp hw.snd_nhds) j
  have he' : tailField N (site N v i) l φ =ᵐ[ν] fun ω => coord (x ω) i := by
    filter_upwards [ht'] with ω hw
    simp_rw [he] at hw
    exact hw.limsup_eq
  refine ⟨⟨?_,?_⟩,he'⟩
  · intro r
    have ha (k : ℕ) : Measurable[outside (radius N r (site N v i))] (f (k+r)) := by
      have hb : Monotone (fun j => radius N j (site N v i)) := monotone_nat_of_le_succ (fun j => radius_inc N j (site N v i))
      have hc : k+r ≤ φ (k+r) := hφ.id_le (k+r)
      exact (hm (k+r)).mono (outside_anti (hb (show r ≤ 2*φ (k+r)+2 by omega))) le_rfl
    have hh := Measurable.limsup ha
    have heq (ω : V → Bool) :
        limsup (fun k => f (k+r) ω) atTop = tailField N (site N v i) l φ ω := by
      rw [limsup_nat_add (fun k => f k ω) r]
      simp_rw [he]
      rfl
    simp_rw [heq] at hh
    exact hh
  · intro g hg hg'
    have hh (k : ℕ) : (∫ ω, f k ω * g ω ∂ν) =
        ∫ ω, (if ω (site N v i) then (1:ℝ) else 0)*g ω ∂ν :=
      b.shell.conditional i (2*φ k) g (by rw [hr]; exact hg _) hg'
    have hh' : Tendsto (fun k => ∫ ω, f k ω * g ω ∂ν) atTop
        (𝓝 (∫ ω, tailField N (site N v i) l φ ω * g ω ∂ν)) := by
      apply tendsto_integral_of_dominated_convergence (fun _ => (1:ℝ))
      · intro k
        exact (((hm k).mul (hg _)).mono (outside_sub _) le_rfl).aestronglyMeasurable
      · exact integrable_const _
      · intro k
        apply Eventually.of_forall
        intro ω
        have hf : 0 ≤ f k ω ∧ f k ω ≤ 1 := b.shell.bounded _ _ i
        rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg hf.1 (hg' ω).1)]
        exact (mul_le_of_le_one_right hf.1 (hg' ω).2).trans hf.2
      · filter_upwards [he',ht'] with ω hw hu
        rw [hw]
        exact hu.mul_const _
    exact tendsto_nhds_unique hh' (tendsto_const_nhds.congr fun k => (hh k).symm)

/-- The center odds equation and the two-site vacancy bound hold for the
actual tail conditional occupation probabilities (paper §6, `cr:bp`). -/
theorem GibbsBalls.posterior_aligned (h : GibbsBalls a ν l hl) (v : V)
    (hd : 0 < d) (hp : 0 < l) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧
      (∀ i : Option (Fin d), TailPosterior N ν (site N v i) (tailField N (site N v i) l φ)) ∧
      ∀ᵐ ω ∂ν, Aligned l (posteriorStar N v l φ ω) := by
  let b := h.balls v
  obtain ⟨x,φ,_,hφ,ht⟩ := b.shell.subsequence
  have hc := fun i => h.tail_coord v i hφ (ht.mono fun _ hw => hw.1)
  refine ⟨φ,hφ,fun i => (hc i).1,?_⟩
  have he : ∀ᵐ ω ∂ν, ∀ i : Option (Fin d),
      tailField N (site N v i) l φ ω = coord (x ω) i := ae_all_iff.mpr (fun i => (hc i).2)
  filter_upwards [ht,he] with ω hw hω
  have hal := (aligned_closed d l).mem_of_tendsto hw.2
    (Eventually.of_forall fun k => b.aligned hd hp (φ k) ω)
  have hey : posteriorStar N v l φ ω = x ω :=
    Prod.ext (hω none) (funext fun j => hω (some j))
  rwa [hey]

/-- Paper §6, `cr:low`. The residual vanishes because this is the exact
limiting Gibbs star, so the error is nonnegative without an approximation term. -/
theorem Aligned.low_equation {β τ : ℝ} {x : Star d} (e : Aligned l x)
    (r : Vacancy.Ready d β) (hp : 0 < l) (hl' : l ≤ 1.05)
    (hτ : τ ≤ power d (-β)) (hx : x.1 ≤ τ) :
    let R := ∏ j, (1-upper τ (x.2 j))
    let M := ∑ j, lower τ (x.2 j)
    0 < R ∧ 0 ≤ log (l*R/x.1)-M ∧
      log (l*R/x.1)-M ≤ 8*power d (-β)*(L d+M) := by
  obtain ⟨hs,_,hn,hz⟩ := e.equation hp
  have ha (i : Fin d) : ¬ τ < x.2 i → x.2 i ≤ power d (-β) :=
    fun hi => (le_of_not_gt hi).trans hτ
  have hr (i : Fin d) : 0 < x.2 i ∧ x.2 i ≤ 0.514 := by
    refine ⟨(hn i).1,(hn i).2.1.trans ?_⟩
    exact (div_le_iff₀ (by positivity)).mpr (by linarith)
  have h := Field.local_low r univ (A:=fun i => τ < x.2 i) hr ha hs (hx.trans hτ) hp hl'
  simpa only [upper,lower,Field.high,Field.low,hz,sub_self,abs_zero,mul_zero,add_zero] using h

/-- The low-site inequality holds almost surely on any genuine Gibbs tail
star and at every threshold up to the paper's cutoff. -/
theorem GibbsBalls.posterior_low_equation (h : GibbsBalls a ν l hl) (v : V)
    {β : ℝ} (r : Vacancy.Ready d β) (hd : 0 < d) (hp : 0 < l) (hl' : l ≤ 1.05) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧
      (∀ i : Option (Fin d), TailPosterior N ν (site N v i) (tailField N (site N v i) l φ)) ∧
      ∀ᵐ ω ∂ν, ∀ τ ≤ power d (-β),
        let x := posteriorStar N v l φ ω
        x.1 ≤ τ →
        let R := ∏ j, (1-upper τ (x.2 j))
        let M := ∑ j, lower τ (x.2 j)
        0 < R ∧ 0 ≤ log (l*R/x.1)-M ∧
          log (l*R/x.1)-M ≤ 8*power d (-β)*(L d+M) := by
  obtain ⟨φ,hφ,hp₀,he⟩ := h.posterior_aligned v hd hp
  exact ⟨φ,hφ,hp₀,he.mono fun _ hw _ ht hx => hw.low_equation r hp hl' ht hx⟩

end
end Transition.Band
#print axioms Transition.Band.GibbsBalls.posterior_low_equation
