import Transition.GeometryVacancyFineMoment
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
variable {a z : ℝ}

def α : ℝ := jointSmall 1000/10000

theorem fine_ready : ∀ᶠ d in atTop, Ready d β ∧ Ready d α := by
  exact (ready_eventually (by norm_num [β] : 0 < β) (by norm_num [β])).and
    (ready_eventually (by norm_num [α,jointSmall] : 0 < α) (by norm_num [α,jointSmall]))

theorem endpoint_mass (r : Ready d β) (r' : Ready d α) (e : Supersolution G l p)
    (hp : Concentrated d l p) (hs : Scale d s) (hg : Entry d n G)
    (hm : (d:ℝ)/n*totalMismatch G l p ≤ 1)
    (hz : 0.9999999 ≤ z) (ha : a ≤ power d (-β)) :
    z*(L d-0.1) ≤ B d (level a (down z p)) (down z p) := by
  let H := level (power d (-α)) p
  have hin (i) (hi : i ∈ H) : power d (-α)/2 ≤ p i := by
    linarith only [(e.sites i).1,(mem_filter.mp hi).2]
  have hout (i) (hi : i ∉ H) : p i ≤ power d (-α) :=
    le_of_not_gt fun h => hi (mem_filter.mpr ⟨mem_univ _,h⟩)
  have ht := (hp (level (power d (-β)) p)
    (fun i hi => by linarith only [(e.sites i).1,(mem_filter.mp hi).2])
    (fun i hi => le_of_not_gt fun h => hi (mem_filter.mpr ⟨mem_univ _,h⟩))).2 s hs
  have hB : L d-0.1 ≤ B d H p := by
    rcases hg s hs l p e hm H hin hout with h|h
    · have hc : ((strong p).card:ℝ) ≤ H.card := by
        apply Nat.cast_le.mpr
        apply card_le_card
        intro i hi
        by_contra h
        have h₁ : power d (-α) ≤ tiny d α :=
          rpow_le_rpow_of_exponent_le r.one (by linarith [r'.pos])
        linarith only [(mem_filter.mp hi).2,hout i h,h₁,r'.negligible]
      have hu : (strong p).card/N n d ≤ 2*y d α := by
        rw [← mul_assoc] at h
        rcases (show 0 ≤ N n d by unfold N; positivity).eq_or_lt with hn|hn
        · rw [← hn,div_zero]; unfold y power; positivity
        exact (div_le_iff₀ hn).mpr (hc.trans h)
      have hy : y d α ≤ 1 := rpow_le_one_of_one_le_of_nonpos r.one (by linarith [r'.pos])
      exact False.elim (by linarith only [ht.1,hu,hy,r.logbig])
    exact h
  have hz₀ : 0 < z := by linarith
  have ha' : a ≤ z*power d (-α) := by
    have h : power d (-β) ≤ tiny d β*power d (-α) := by
      unfold tiny power
      rw [← rpow_add r.hp]
      exact rpow_le_rpow_of_exponent_le r.one (by norm_num [β,α,jointSmall])
    exact ha.trans (h.trans (mul_le_mul_of_nonneg_right (by linarith [r.negligible])
      (rpow_nonneg r.hp.le _)))
  have hsub : H ⊆ level a (down z p) :=
    fun i hi => mem_filter.mpr ⟨mem_univ _,ha'.trans_lt
      (mul_lt_mul_of_pos_left (mem_filter.mp hi).2 hz₀)⟩
  refine (mul_le_mul_of_nonneg_left hB hz₀.le).trans ?_
  rw [mass_eq,mass_eq,← mul_div_assoc,mul_sum]
  exact div_le_div_of_nonneg_right (sum_le_sum_of_subset_of_nonneg hsub
    (fun i _ _ => mul_nonneg hz₀.le (e.sites i).1.le)) (by unfold N; positivity)

end
end Transition.Field.Fine
#print axioms Transition.Field.Fine.endpoint_mass

