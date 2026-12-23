import Transition.RateGibbsBand

namespace Transition.Band
noncomputable section
open Filter Classical MeasureTheory Real
open scoped Topology
variable {V : Type} {d : ℕ} {N : V → Fin d → V} {a : Forward N} {l : ℝ} {hl : 0 ≤ l}
  {ν : Measure (V → Bool)} [IsProbabilityMeasure ν]

/-- A version of the root occupation given the spin tail. Measurability
in every ball exterior is measurability in their intersection. -/
def TailPosterior (N : V → Fin d → V) (ν : Measure (V → Bool)) (v : V)
    (p : (V → Bool) → ℝ) :=
  (∀ k, Measurable[outside (radius N k v)] p) ∧
  ∀ g : (V → Bool) → ℝ, (∀ k, Measurable[outside (radius N k v)] g) →
    (∀ ω, 0 ≤ g ω ∧ g ω ≤ 1) →
    (∫ ω, p ω * g ω ∂ν) = ∫ ω, (if ω v then (1:ℝ) else 0) * g ω ∂ν

def tailField (N : V → Fin d → V) (v : V) (l : ℝ) (φ : ℕ → ℕ) (s : V → Bool) :=
  limsup (fun k => rootMsg N s l (2*φ k+2) v) atTop

set_option maxHeartbeats 1000000 in
theorem GibbsBalls.tail (h : GibbsBalls a ν l hl) (v : V)
    {φ : ℕ → ℕ} (hφ : StrictMono φ) {x : (V → Bool) → Star d}
    (ht : ∀ᵐ s ∂ν, Tendsto (fun k => (h.balls v).field (2*φ k) s) atTop (𝓝 (x s))) :
    TailPosterior N ν v (tailField N v l φ) ∧
      tailField N v l φ =ᵐ[ν] fun s => (x s).1 := by
  let b := h.balls v
  let f := fun k s => (b.field (2*φ k) s).1
  have he (k s) : f k s = rootMsg N s l (2*φ k+2) v := congrArg Prod.fst (h.field v (φ k) s)
  have hm (k) : Measurable[outside (radius N (2*φ k+2) v)] (f k) := by
    have hh := b.shell.adapted none (2*φ k)
    have hu : b.exterior none (2*φ k) = outside (radius N (2*φ k+2) v) := by
      simp only [b,balls,center,site,ite_self]
    rw [hu] at hh
    exact hh
  have he' : tailField N v l φ =ᵐ[ν] fun s => (x s).1 := by
    filter_upwards [ht] with s hs
    have hh : Tendsto (fun k => f k s) atTop (𝓝 (x s).1) := hs.fst_nhds
    simp_rw [he] at hh
    exact hh.limsup_eq
  refine ⟨⟨?_,?_⟩,he'⟩
  · intro r
    have ha (k : ℕ) : Measurable[outside (radius N r v)] (f (k+r)) := by
      have hb : Monotone (fun j => radius N j v) := monotone_nat_of_le_succ (fun j => radius_inc N j v)
      have hc : k+r ≤ φ (k+r) := hφ.id_le _
      exact (hm (k+r)).mono (outside_anti (hb (show r ≤ 2*φ (k+r)+2 by omega))) le_rfl
    have hh := Measurable.limsup ha
    have heq (s : V → Bool) :
        limsup (fun k => f (k+r) s) atTop = tailField N v l φ s := by
      rw [limsup_nat_add (fun k => f k s) r]
      simp_rw [he]
      rfl
    simp_rw [heq] at hh
    exact hh
  · intro g hg hg'
    have hh (k : ℕ) : (∫ s, f k s * g s ∂ν) =
        ∫ s, (if s v then (1:ℝ) else 0)*g s ∂ν := by
      have hu : b.exterior none (2*φ k) = outside (radius N (2*φ k+2) v) := by
        simp only [b,balls,center,site,ite_self]
      exact b.shell.conditional none (2*φ k) g (by rw [hu]; exact hg _) hg'
    have hh' : Tendsto (fun k => ∫ s, f k s * g s ∂ν)
        atTop (𝓝 (∫ s, tailField N v l φ s * g s ∂ν)) := by
      apply tendsto_integral_of_dominated_convergence (fun _ => (1:ℝ))
      · intro k
        exact (((hm k).mul (hg _)).mono (outside_sub _) le_rfl).aestronglyMeasurable
      · exact integrable_const _
      · intro k
        apply Filter.Eventually.of_forall
        intro s
        have hf : 0 ≤ f k s ∧ f k s ≤ 1 := b.shell.bounded _ _ none
        rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg hf.1 (hg' s).1)]
        exact (mul_le_of_le_one_right hf.1 (hg' s).2).trans hf.2
      · filter_upwards [he',ht] with s hs ht'
        rw [hs]
        exact ht'.fst_nhds.mul_const _
    exact tendsto_nhds_unique hh' (tendsto_const_nhds.congr fun k => (hh k).symm)

theorem Aligned.adjacent_vacancy {x : Star d} (h : Aligned l x) (hl : 0 ≤ l)
    (j : Fin d) : 1/(1+l)^2 ≤ 1-x.1-x.2 j := by
  have he : 1/(1+l) = 1-l/(1+l) := by field_simp
  have ha : 1/(1+l) ≤ 1-x.1 := by rw [he]; exact sub_le_sub_left h.2.1 _
  rw [show 1/(1+l)^2 = (1/(1+l))^2 by rw [div_pow,one_pow],pow_two]
  refine (mul_le_mul_of_nonneg_left ha (by positivity : 0 ≤ 1/(1+l))).trans ?_
  rw [he]
  linarith only [(h.2.2.1 j).2]

end
end Transition.Band
#print axioms Transition.Band.GibbsBalls.tail
#print axioms Transition.Band.Aligned.adjacent_vacancy
