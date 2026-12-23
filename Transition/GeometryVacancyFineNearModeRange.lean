import Transition.GeometryVacancyFineNearModes
namespace Transition.Field.Fine.Refined
noncomputable section
open Real P8Hardcore Finset Classical Filter Vacancy Band MeasureTheory
open scoped Topology
variable {V : Type} {d : ℕ} {N : V → Fin d → V} {a : Forward N} {v : V}
  {l B δ : ℝ} {z : ℕ → ℝ} {ν : Measure (V → Bool)} [IsProbabilityMeasure ν]
  {n : ℕ → ℕ} {G : ∀ k, SimpleGraph (Fin (n k))}
  {σ : ∀ k, Fin (n k) → Bool} {c : ∀ k, RandomCover N v (G k) (σ k)}
  {b s t : ℝ}


def rangeChoice (d : ℕ) (B δ : ℝ) :=
  B = shortEnd d ∧ δ = power d (-0.2405) ∨
  B = log 1.05 ∧ δ = power d (-2*(jointKappa 1000/10))

theorem rangeChoice.bound (r : rangeChoice d B δ) (ht : t ≤ B) : exp t ≤ 1.05 := by
  refine (exp_le_exp.mpr ?_).trans_eq (exp_log (by norm_num : (0:ℝ)<1.05))
  exact ht.trans (r.elim (fun h => h.1.le.trans (min_le_right _ _)) (fun h => h.1.le))

theorem mode_limit (q : Degree d) (r : Regime d) (hs : Scale d s)
    (ht : TreeShape a) (ha : CoverLimit N v c ν id) (hG : Gibbs N ν (exp t))
    (hg : ∀ᶠ k in atTop, Refined.Event d (n k) (G k)) (hl : 0 ≤ t)
    (hu : t ≤ B) (hr : rangeChoice d B δ) :
    Homogeneous a v ν (exp t) ∨
      profileWitness d s t δ (d*(ν {ω | ω v = true}).toReal) := by
  by_cases hh : Homogeneous a v ν (exp t)
  · exact Or.inl hh
  right
  have h₁ := hr.bound hu
  rcases hr with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · have h₂ := refined_nonhomogeneous q r hs ht ha hG hg (one_le_exp_iff.mpr hl)
      (exp_le_exp.mpr (hu.trans (min_le_left _ _))) hh
    rw [log_exp] at h₂
    exact h₂
  obtain ⟨x,hx⟩ := reference_exists q.pos (exp_pos t)
  obtain ⟨α,w⟩ := r.1
  have h₂ := (empirical_profile q.pos (anchor w (exp_pos t) h₁ hx) hs
    (hg.mono fun _ hk => hk.1.1) ht ha hG).resolve_left hh
  rw [log_exp] at h₂
  obtain ⟨y,hy,_,hz⟩ := h₂
  exact ⟨y,hy,hz⟩

end
end Transition.Field.Fine.Refined
#print axioms Transition.Field.Fine.Refined.mode_limit
