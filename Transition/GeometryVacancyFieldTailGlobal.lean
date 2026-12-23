import Transition.GeometryVacancyFieldTailLow
import Transition.RateBandRoot

namespace Transition.Band
noncomputable section
open Filter Classical MeasureTheory Real Finset

variable {V : Type} {d : ℕ} {N : V → Fin d → V} {a : Forward N} {l : ℝ} {hl : 0 ≤ l}
  {ν : Measure (V → Bool)} [IsProbabilityMeasure ν]

/-- The testing identity determines an integrable tail posterior up to null sets. -/
theorem TailPosterior.ae_eq {v : V} {p q : (V → Bool) → ℝ}
    (hp : TailPosterior N ν v p) (hq : TailPosterior N ν v q)
    (hpi : Integrable p ν) (hqi : Integrable q ν) : p =ᵐ[ν] q := by
  have oneWay (f g : (V → Bool) → ℝ) (hf : TailPosterior N ν v f)
      (hg : TailPosterior N ν v g) (hfi : Integrable f ν) (hgi : Integrable g ν) : f ≤ᵐ[ν] g := by
    let S := {ω : V → Bool | g ω < f ω}
    let t := S.indicator (fun _ => (1:ℝ))
    have hS (k : ℕ) : @MeasurableSet _ (outside (radius N k v)) S :=
      measurableSet_lt (hg.1 k) (hf.1 k)
    have hm (k : ℕ) : Measurable[outside (radius N k v)] t := measurable_const.indicator (hS k)
    have ht (ω : V → Bool) : 0 ≤ t ω ∧ t ω ≤ 1 := by
      by_cases hw : ω ∈ S <;> simp [t, hw]
    have hS' : MeasurableSet S := (outside_sub _ : outside (radius N 0 v) ≤ _ ) _ (hS 0)
    have he (u : (V → Bool) → ℝ) (ω : V → Bool) : u ω * t ω = S.indicator u ω := by
      by_cases hw : ω ∈ S <;> simp [t, hw]
    have hf' : Integrable (fun ω => f ω * t ω) ν := (hfi.indicator hS').congr (Eventually.of_forall fun ω => (he f ω).symm)
    have hg' : Integrable (fun ω => g ω * t ω) ν := (hgi.indicator hS').congr (Eventually.of_forall fun ω => (he g ω).symm)
    have hn (ω : V → Bool) : 0 ≤ f ω * t ω - g ω * t ω := by
      rw [← sub_mul]
      by_cases hw : ω ∈ S
      · exact mul_nonneg (sub_nonneg.mpr (le_of_lt (show g ω < f ω from hw))) (ht ω).1
      · simp [t, hw]
    have hz : (∫ ω, f ω * t ω - g ω * t ω ∂ν) = 0 := by
      rw [integral_sub hf' hg',hf.2 t hm ht,hg.2 t hm ht,sub_self]
    filter_upwards [(integral_eq_zero_iff_of_nonneg hn (hf'.sub hg')).mp hz] with ω hw
    apply le_of_not_gt
    intro hlt
    have hw' : ω ∈ S := hlt
    change f ω * t ω - g ω * t ω = 0 at hw
    simp only [t,Set.indicator_of_mem hw',mul_one,sub_eq_zero] at hw
    exact (ne_of_lt hlt) hw.symm
  filter_upwards [oneWay p q hp hq hpi hqi,oneWay q p hq hp hqi hpi] with ω h₁ h₂
  exact le_antisymm h₁ h₂

private theorem tail_integrable {v : V} {p : (V → Bool) → ℝ}
    (hp : TailPosterior N ν v p) (h01 : ∀ᵐ ω ∂ν, 0 ≤ p ω ∧ p ω ≤ 1) : Integrable p ν := by
  refine (integrable_const (μ:=ν) (1:ℝ)).mono'
    ((hp.1 0).mono (outside_sub _) le_rfl).aestronglyMeasurable ?_
  filter_upwards [h01] with ω hw
  rw [Real.norm_eq_abs,abs_of_nonneg hw.1]
  exact hw.2

/-- A single field can be used at all vertices. For each fixed root its star
satisfies the exact limiting Gibbs relation, including the low-site bound. -/
theorem GibbsBalls.posterior_field (h : GibbsBalls a ν l hl) (hd : 0 < d) (hp : 0 < l) :
    ∃ p : V → (V → Bool) → ℝ,
      (∀ v, TailPosterior N ν v (p v)) ∧
      ∀ v, ∀ᵐ ω ∂ν, Aligned l (p v ω, fun j => p (N v j) ω) := by
  choose φ _ ht ha using fun v => h.posterior_aligned v hd hp
  let p := fun v => tailField N v l (φ v)
  have hθ : l/(1+l) ≤ 1 := by
    apply (div_le_iff₀ (by positivity)).mpr
    linarith
  have hB (v : V) (i : Option (Fin d)) :
      ∀ᵐ ω ∂ν, 0 ≤ tailField N (site N v i) l (φ v) ω ∧
        tailField N (site N v i) l (φ v) ω ≤ 1 := by
    filter_upwards [ha v] with ω hw
    have he := hw.equation hp
    cases i with
    | none => exact ⟨he.1.le,he.2.1.trans hθ⟩
    | some j => exact ⟨(he.2.2.1 j).1.le,(he.2.2.1 j).2.1.trans hθ⟩
  refine ⟨p,fun v => ht v none,?_⟩
  intro v
  have he (j : Fin d) : tailField N (N v j) l (φ v) =ᵐ[ν] p (N v j) := by
    exact (ht v (some j)).ae_eq (ht (N v j) none)
      (tail_integrable (ht v (some j)) (hB v (some j)))
      (tail_integrable (ht (N v j) none) (hB (N v j) none))
  filter_upwards [ha v,ae_all_iff.mpr he] with ω hw hω
  have hc : posteriorStar N v l (φ v) ω = (p v ω, fun j => p (N v j) ω) :=
    Prod.ext rfl (funext hω)
  exact hc ▸ hw

/-- On a countable tree the same exceptional null set works for all sites.
The cutoff may be any threshold up to d⁻ᵝ, including atoms. -/
theorem GibbsBalls.posterior_field_low [Countable V] (h : GibbsBalls a ν l hl)
    {β : ℝ} (r : Vacancy.Ready d β) (hd : 0 < d) (hp : 0 < l) (hl' : l ≤ 1.05) :
    ∃ p : V → (V → Bool) → ℝ,
      (∀ v, TailPosterior N ν v (p v)) ∧
      ∀ᵐ ω ∂ν, ∀ v, ∀ τ ≤ power d (-β), p v ω ≤ τ →
        let R := ∏ j, (1-upper τ (p (N v j) ω))
        let M := ∑ j, lower τ (p (N v j) ω)
        0 < R ∧ 0 ≤ log (l*R/p v ω)-M ∧
          log (l*R/p v ω)-M ≤ 8*power d (-β)*(L d+M) := by
  obtain ⟨p,hp',ha⟩ := h.posterior_field hd hp
  refine ⟨p,hp',?_⟩
  filter_upwards [ae_all_iff.mpr ha] with ω hw
  intro v τ hτ hv
  exact (hw v).low_equation r hp hl' hτ hv

/-- `cr:low` for the Gibbs law on an ordinary d-regular tree. Countability
follows from connectedness and the exhaustion by finite graph balls. -/
theorem tree_posterior_low {T : SimpleGraph V} (v : V) (hT : T.IsTree)
    (hreg : ∀ w, (T.neighborSet w).ncard = d) (hG : TreeGibbs T ν l)
    {β : ℝ} (r : Vacancy.Ready d β) (hd : 0 < d) (hp : 0 < l) (hl' : l ≤ 1.05) :
    ∃ (N : V → Fin d → V) (p : V → (V → Bool) → ℝ), TreePorts T N ∧
      (∀ w, TailPosterior N ν w (p w)) ∧
      ∀ᵐ ω ∂ν, ∀ w, ∀ τ ≤ power d (-β), p w ω ≤ τ →
        let R := ∏ j, (1-upper τ (p (N w j) ω))
        let M := ∑ j, lower τ (p (N w j) ω)
        0 < R ∧ 0 ≤ log (l*R/p w ω)-M ∧
          log (l*R/p w ω)-M ≤ 8*power d (-β)*(L d+M) := by
  obtain ⟨N,hN,b,hb⟩ := regular_tree_shape hT hd hreg
  have hcover : (⋃ k : ℕ, (↑(radius N k v):Set V)) = Set.univ := by
    ext w
    simp only [Set.mem_iUnion,Finset.mem_coe,Set.mem_univ,iff_true]
    obtain ⟨p⟩ := hT.1 v w
    exact ⟨p.length,(radius_path hN p.length v w).mpr ⟨p,le_rfl⟩⟩
  have hcount : (Set.univ : Set V).Countable := by
    rw [← hcover]
    exact Set.countable_iUnion fun k => (radius N k v).countable_toSet
  letI : Countable V := Set.countable_univ_iff.mp hcount
  obtain ⟨p,hp',ha⟩ := ((hN.gibbs_iff.mp hG).balls hb hp.le).posterior_field_low r hd hp hl'
  exact ⟨N,p,hN,hp',ha⟩

end
end Transition.Band
#print axioms Transition.Band.GibbsBalls.posterior_field_low
#print axioms Transition.Band.tree_posterior_low
