import Transition.RateBandTransfer

namespace Transition.Band
noncomputable section
open P8Hardcore Real Finset Filter Classical MeasureTheory
open scoped Topology
variable {d : ℕ} {l τ B : ℝ} {μ : Measure (Star d)} {n : ℕ → ℕ}
  {G : ∀ k, Graph (n k)} {p : ∀ k, Fin (n k) → ℝ}

theorem Approx.cuts (h : Approx G p τ μ) (hL : 100 ≤ L d) (ht : τ ≤ 1/L d^10)
    (hg : ∀ᶠ k in atTop, RateCut d (n k) (G k))
    (hw : ∀ k i, 0 ≤ p k i ∧ p k i ≤ 1) :
    let M := moment τ μ low
    let W := moment τ μ free
    let Q := moment τ μ lowEdges
    let V := moment τ μ freeEdges
    0 ≤ M ∧ W ≤ d ∧
    M*M-(1/L d^4)*M*M-2000*L d^5*(1/L d^10)*M ≤ Q ∧
    V ≤ W*M+(1/L d^4)*W*M+1000*L d^5*((1/L d^10)*W+M) := by
  intro M W Q V
  have hm := h.limit low (by unfold low; fun_prop)
  have hW := h.limit free (by unfold free; fun_prop)
  have hQ := h.limit lowEdges (by unfold lowEdges low; fun_prop)
  have hV := h.limit freeEdges (by unfold freeEdges free; fun_prop)
  have hx (k : ℕ) (i : Fin (n k)) := (graph_range (G k) (p k) (hw k) hL ht i).2
  have he (k : ℕ) (hk : RateCut d (n k) (G k)) :=
    rate_low_cuts hk hL (lower τ ∘ p k) (free ∘ graphRow (G k) τ (p k))
      (fun i => (hx k i).1) (fun i => (hx k i).2)
  refine ⟨ge_of_tendsto' hm ?_,le_of_tendsto' hW ?_,?_,?_⟩
  · intro k
    exact mul_nonneg (Nat.cast_nonneg _) (div_nonneg (sum_nonneg
      (fun i _ => (hx k i).1.1)) (Nat.cast_nonneg _))
  · intro k
    exact (finite_mass_range d (free ∘ graphRow (G k) τ (p k)) (fun i => (hx k i).2)).2
  · have hu := ((hm.mul hm).sub ((hm.const_mul (1/L d^4)).mul hm)).sub
      (hm.const_mul (2000*L d^5*(1/L d^10)))
    exact le_of_tendsto_of_tendsto hu hQ (hg.mono fun k hk => (he k hk).1)
  · have hu := ((hW.mul hm).add ((hW.const_mul (1/L d^4)).mul hm)).add
      (((hW.const_mul (1/L d^10)).add hm).const_mul (1000*L d^5))
    exact le_of_tendsto_of_tendsto hV hu (hg.mono fun k hk => (he k hk).2)

def Event (d n : ℕ) (G : Graph n) := 0 < n ∧ RateCut d n G ∧ RateR d n G ∧ RateThinWeighted d n G

theorem event_whp : ∀ᶠ d in atTop, WithHighProbabilityDegree d (Event d) := by
  filter_upwards [large_degree,rate_tests_whp,rate_thin_weighted_whp] with d hd h ht
  exact whp_pair h ht (fun _ hn _ hh he => ⟨hd.1.trans hn,hh.1.1,hh.2,he⟩)

theorem Approx.band (h : Approx G p τ μ) (hd : 0 < d) (hL : 100 ≤ L d)
    (r : RateHighReady d B) (hl : 1 ≤ l) (hlB : l ≤ B)
    (ht : 1/(2*L d^10) ≤ τ) (ht' : τ ≤ 1/L d^10)
    (hg : ∀ᶠ k in atTop, Event d (n k) (G k))
    (hw : ∀ k i, 0 ≤ p k i ∧ p k i ≤ 1)
    (hx : ∀ᵐ x ∂μ, TreeEquation l x) :
    L d-22*log (L d) ≤ d*(∫ x, x.1 ∂μ) ∧
      d*(∫ x, x.1 ∂μ) ≤ 2*(l/(1+l))*L d+28*log (L d) := by
  have hl' : 2*l ≤ L d := by linarith [r.hB]
  have hh : ∀ᵐ x ∂μ, Local d l (treeRow τ x) :=
    hx.mono (fun _ h₀ => local_tree hL hl hl' ht ht' h₀)
  have ht₁ := h.high_bound r hl hlB (hg.mono (fun _ h₀ => h₀.2.2.2))
    (fun k i => (graph_range (G k) (p k) (hw k) hL ht' i).1.1) hh
  have hs : moment τ μ high < 2.5*L d := by
    have hp : 0 < L d := by linarith
    have h₁ : 0 ≤ log (L d) := log_nonneg (by linarith)
    have h₂ : 8*log (L d)/L d ≤ 8 := (div_le_iff₀ hp).mpr (by
      linarith [log_le_sub_one_of_pos hp])
    have h₃ : l/(1+l) ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
    refine ht₁.trans_lt ((mul_le_of_le_one_left (by positivity) h₃).trans_lt ?_)
    linarith
  obtain ⟨hu,hv⟩ := h.tangents hl hh
  obtain ⟨hm,hW,hQ,hV⟩ := h.cuts hL ht' (hg.mono fun _ h₀ => h₀.2.1) hw
  obtain ⟨he,he'⟩ := h.free_bound hd hL ht ht'
    (hg.mono (fun _ h₀ => ⟨h₀.1,h₀.2.2.1⟩)) hw hs
  have hm' := coarse_mass hL hl (by linarith) hW hQ hu
  rw [← h.total]
  exact rate_band_scalar hL hl (by linarith) hm hm' ht₁ he he' hQ hV hu hv

/-- Explicit constants in R2 Lemma critical-band for every tree marginal law
with its high/low empirical approximants. -/
theorem band_with_approximants (B : ℝ) :
    ∀ᶠ d in atTop, WithHighProbabilityDegree d (Event d) ∧
    ∀ l : ℝ, 1 ≤ l → l ≤ B → ∀ τ : ℝ, 1/(2*L d^10) ≤ τ → τ ≤ 1/L d^10 →
    ∀ (n : ℕ → ℕ) (G : ∀ k, Graph (n k)) (p : ∀ k, Fin (n k) → ℝ) (μ : Measure (Star d)),
      IsProbabilityMeasure μ →
      (∀ᶠ k in atTop, Event d (n k) (G k)) → (∀ k i, 0 ≤ p k i ∧ p k i ≤ 1) →
      Approx G p τ μ → (∀ᵐ x ∂μ, TreeEquation l x) →
      L d-22*log (L d) ≤ d*(∫ x, x.1 ∂μ) ∧
        d*(∫ x, x.1 ∂μ) ≤ 2*(l/(1+l))*L d+28*log (L d) := by
  filter_upwards [large_degree,rate_high_ready B,event_whp] with d hd r he
  refine ⟨he,?_⟩
  intro l hl hlB τ ht ht' n G p μ _ hg hw h hx
  exact h.band hd.1 (by linarith [hd.2]) r hl hlB ht ht' hg hw hx

end
end Transition.Band
#print axioms Transition.Band.band_with_approximants
