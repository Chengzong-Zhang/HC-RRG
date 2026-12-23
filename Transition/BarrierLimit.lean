import Transition.BarrierOccupancy
namespace Transition
noncomputable section
open Real Filter Set MeasureTheory
open scoped Topology

/-- Order bounds survive averaging over probability laws. -/
def scalarUpper (E : ℝ → Prop) (p : ℝ) := ∀ c : ℝ, (∀ y, E y → y ≤ c) → p ≤ c

def scalarLower (E : ℝ → Prop) (q : ℝ) := ∀ c : ℝ, (∀ y, E y → c ≤ y) → c ≤ q

theorem scalar_bounds {X : Type*} [MeasurableSpace X] {μ : Measure X}
    [IsProbabilityMeasure μ] {f : X → ℝ} (hi : Integrable f μ) {E : ℝ → Prop}
    (he : ∀ᵐ x ∂μ, E (f x)) :
    scalarUpper E (∫ x, f x ∂μ) ∧ scalarLower E (∫ x, f x ∂μ) := by
  constructor
  · intro c hc
    simpa using integral_mono_ae hi (integrable_const c) (he.mono fun _ h => hc _ h)
  · intro c hc
    simpa using integral_mono_ae (integrable_const c) hi (he.mono fun _ h => hc _ h)

def profileLimit (d : ℕ) (s b δ p q : ℝ) :=
  scalarUpper (fun x => x ≤ L d ∨ profileWitness d s b δ x) p ∧
  scalarLower (profileWitness d s b δ) q

variable {d : ℕ} {s B a δ b p q : ℝ}

theorem limit_occupation (hc : Critical d s B a)
    (hb : 0 ≤ b) (hu : b+δ ≤ 0.05) (hδ : 0 < δ) (he : profileLimit d s b δ p q) :
    B < b+δ ∧ p-q ≤ integralWidth d s (b+δ) + 2*δ := by
  have hex : ∃ y, profileWitness d s b δ y := by
    by_contra! hn
    have h := he.2 (q+1) (fun y hy => False.elim (hn y hy))
    linarith
  obtain ⟨y,hy⟩ := hex
  refine ⟨(occupation_window hc hb hu hδ (Or.inl (le_refl (L d))) hy).1,?_⟩
  apply sub_le_iff_le_add.mpr
  apply he.1
  intro x hx
  rw [add_comm]
  apply sub_le_iff_le_add.mp
  apply he.2
  intro z hz
  linarith only [(occupation_window hc hb hu hδ hx hz).2]

/-- A convergent subsequence is enough to exclude an entire sequence of
violations. The two limiting mixtures may differ. -/
theorem eventual_occupation (hc : Critical d s B a) (hδ : 0 < δ)
    {b' p' q' : ℕ → ℝ} (ht : Tendsto b' atTop (𝓝 b))
    (hp : Tendsto p' atTop (𝓝 p)) (hq : Tendsto q' atTop (𝓝 q))
    (hb : 0 ≤ b) (hu : b+δ ≤ 0.05) (he : profileLimit d s b δ p q) :
    ∀ᶠ i in atTop, B < b' i + δ ∧
      p' i - q' i ≤ integralWidth d s (b' i+δ) + 3*δ := by
  obtain ⟨h1,h2⟩ := limit_occupation hc hb hu hδ he
  have h3 := ht.add_const δ
  have h4 := ((integrated_speed hc.hd hc.hl hc.hs (b := b+δ)
    ⟨by linarith,by linarith⟩).2.tendsto.comp h3).add_const (3*δ)
  have h5 : p-q < integralWidth d s (b+δ) + 3*δ := by linarith
  obtain ⟨c,hu',hv'⟩ := exists_between h5
  filter_upwards [h3.eventually (lt_mem_nhds h1),
    (hp.sub hq).eventually (gt_mem_nhds hu'),h4.eventually (lt_mem_nhds hv')] with i u v w
  exact ⟨u,(lt_trans v w).le⟩

end
end Transition
