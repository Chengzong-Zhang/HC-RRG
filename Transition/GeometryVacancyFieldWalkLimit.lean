import Transition.GeometryVacancyFieldWalk
import Transition.GeometryVacancyFieldRootProfile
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
variable {w : V} {b : Forward N} {hl : 0 ≤ l} {φ : ℕ → ℕ}

theorem root_mean_limit (ha : CoverLimit N v c ν id) (w : V) (l q : ℝ) (r : ℕ) :
    Tendsto (fun k => mean ((c k).freq (supportStar N w r)) (cylinderError N w l q r)) atTop
      (𝓝 (∫ ω, |rootMsg N ω l r w-q| ∂ν)) := by
  have h := ha.converges (supportStar N w r)
  have h' := tendsto_finset_sum univ fun i _ =>
    (tendsto_pi_nhds.mp h i).mul_const (cylinderError N w l q r i)
  unfold mean
  have he := finite_integral ν _ (ha.measurable (supportStar N w r)) (cylinderError N w l q r)
  unfold mean at he
  simp only [cylinderError,star_read,msgStar,id_eq] at he
  simp only [cylinderError,id_eq] at h'
  rwa [he] at h'

theorem root_mean_bound (ha : CoverLimit N v c ν id) (rev : ∀ i j, ∃ k, N (N i j) k = i)
    (hr : ∀ᶠ k in atTop, ∀ i, ((F k).neighborSet i).ncard = d) {t : ℕ}
    (hw : w ∈ Band.radius N t v) (l q : ℝ) (r : ℕ) :
    (∫ ω, |rootMsg N ω l r w-q| ∂ν) ≤ (1+(d:ℝ))^t*(∫ ω, |rootMsg N ω l r v-q| ∂ν) :=
  le_of_tendsto_of_tendsto (root_mean_limit ha w l q r)
    ((root_mean_limit ha v l q r).const_mul _) (hr.mono fun k hk => walk_freq _ rev hk hw l q r)

theorem root_error (h : GibbsBalls b ν l hl)
    (ht : ∀ᵐ ω ∂ν, Tendsto (fun k => rootMsg N ω l (2*φ k+2) v) atTop (𝓝 q)) :
    Tendsto (fun k => ∫ ω, |rootMsg N ω l (2*φ k+2) v-q| ∂ν) atTop (𝓝 0) := by
  let B := h.balls v
  have hm (k) : Measurable (fun ω => rootMsg N ω l (2*k+2) v) := by
    have he : Measurable (fun ω => (B.field (2*k) ω).1) :=
      (B.shell.adapted none _).mono (B.shell.sub none _) le_rfl
    simpa only [B,h.field,msgStar] using he
  have hh : Tendsto (fun k => ∫ ω, |rootMsg N ω l (2*φ k+2) v-q| ∂ν) atTop
      (𝓝 (∫ _ω, (0:ℝ) ∂ν)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => 1+|q|)
      (fun k => ((hm (φ k)).sub measurable_const).norm.aestronglyMeasurable)
      (integrable_const _) ?_ ?_
    · intro k
      exact Eventually.of_forall fun ω => by
        have hu : 0 ≤ rootMsg N ω l (2*φ k+2) v ∧ rootMsg N ω l (2*φ k+2) v ≤ 1 :=
          (star_unit hl _ _ _ _).1
        rw [Real.norm_eq_abs,abs_abs]
        refine (abs_sub _ _).trans (add_le_add ?_ le_rfl)
        rw [abs_of_nonneg hu.1]
        exact hu.2
    · filter_upwards [ht] with ω hw
      simpa only [sub_self,abs_zero] using (hw.sub_const q).abs
  rwa [integral_zero] at hh

theorem all_error (ha : CoverLimit N v c ν id) (h : GibbsBalls b ν l hl)
    (hr : ∀ᶠ k in atTop, ∀ i, ((F k).neighborSet i).ncard = d)
    (ht : ∀ᵐ ω ∂ν, Tendsto (fun k => rootMsg N ω l (2*φ k+2) v) atTop (𝓝 q))
    {t : ℕ} (hw : w ∈ Band.radius N t v) :
    Tendsto (fun k => ∫ ω, |rootMsg N ω l (2*φ k+2) w-q| ∂ν) atTop (𝓝 0) := by
  have hh := (root_error h ht).const_mul ((1+(d:ℝ))^t)
  rw [mul_zero] at hh
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hh
    (fun _ => integral_nonneg fun _ => abs_nonneg _)
    (fun _ => root_mean_bound ha b.rev hr hw l q _)

end
end Transition.Field
#print axioms Transition.Field.all_error

