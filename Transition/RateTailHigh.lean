import Transition.RateTail
import Transition.RateXi

namespace Transition.Band
noncomputable section
open Real Finset Classical Filter MeasureTheory
open scoped Topology
variable {V : Type} {d : ℕ} {N : V → Fin d → V} {a : Forward N} {v : V}
  {l B : ℝ} {ν : Measure (V → Bool)} [IsProbabilityMeasure ν]
  {n : ℕ → ℕ} {G : ∀ k, SimpleGraph (Fin (n k))} {s : ∀ k, Fin (n k) → Bool}
  {c : ∀ k, RandomCover N v (G k) (s k)}

theorem posterior_bounds (hd : 0 < d) (hL : 100 ≤ L d)
    (r : RateHighReady d B) (hl₁ : 1 ≤ l) (hlB : l ≤ B)
    (hg : ∀ᶠ k in atTop, Event d (n k) (G k))
    (ha : CoverLimit N v c ν id) (htree : TreeShape a) (hgibbs : Gibbs N ν l) :
    ∃ (p : (V → Bool) → ℝ) (τ : ℝ), TailPosterior N ν v p ∧
      1/(2*L d^10) ≤ τ ∧ τ ≤ 1/L d^10 ∧ (∀ᵐ s ∂ν, p s ≠ τ) ∧
      (∀ᵐ s ∂ν, l/(l+(1+l)^d) ≤ p s ∧ p s ≤ l/(1+l)) ∧
      d*(∫ s, (if τ < p s then p s else 0) ∂ν) ≤
        (l/(1+l))*(2*L d+8*log (L d)/L d) := by
  have hl : 0 ≤ l := zero_le_one.trans hl₁
  have h := hgibbs.balls htree hl
  let b := h.balls v
  obtain ⟨x,φ,hx,hφ,hsub⟩ := b.shell.subsequence
  obtain ⟨hp,hp'⟩ := h.tail v hφ (x:=x) (hsub.mono fun _ h₀ => h₀.1)
  have hlim : ∀ᵐ ω ∂ν, Tendsto (fun k => msgStar N v ω l (2*φ k+2)) atTop (𝓝 (x ω)) :=
    hsub.mono fun ω hw => hw.1.congr (fun k => h.field v (φ k) ω)
  have he := limit_equation (by linarith : 0 < l) hx (u:=fun k => b.field (2*φ k+1))
    (fun k => Eventually.of_forall (b.aligned hd (by linarith) _)) (hsub.mono fun _ h₀ => h₀.2)
  letI : IsProbabilityMeasure (ν.map x) := isProbabilityMeasure_map hx.aemeasurable
  obtain ⟨τ,ht,ht',ht₀⟩ := choose_threshold (ν.map x) (by linarith : 0 < L d)
  obtain ⟨ψ,hψ,happ⟩ := ha.approx a.rev hl (fun k => 2*φ k+2) x hx hlim ht₀
  have hw (k : ℕ) (i : Fin (n (ψ k))) :
      0 ≤ upper τ (fieldMsg (G (ψ k)) (s (ψ k)) l (2*φ k+2) i) :=
    (graph_range (G (ψ k)) (fieldMsg (G (ψ k)) (s (ψ k)) l (2*φ k+2))
      (fun j => graph_unit hl _ _ j j) hL ht' i).1.1
  have hh := happ.high_bound r hl₁ hlB
    ((hψ.eventually hg).mono fun _ h₀ => h₀.2.2.2) hw
    (he.mono fun _ h₀ => local_tree hL hl₁ (by linarith [r.hB]) ht ht' h₀)
  refine ⟨_,τ,hp,ht,ht',?_,?_,?_⟩
  · filter_upwards [hp',ae_of_ae_map hx.aemeasurable ht₀] with ω ho hn
    rw [ho]
    exact hn.1
  · filter_upwards [hp',hsub] with ω ho hs
    have hu : Aligned l (x ω) := (aligned_closed d l).mem_of_tendsto hs.2
      (Eventually.of_forall fun k => b.aligned hd (by linarith) (φ k) ω)
    rw [ho]
    exact ⟨hu.1,hu.2.1⟩
  · have hm : Measurable (fun z : Star d => high (treeRow τ z)) :=
      Measurable.ite (measurableSet_lt measurable_const measurable_fst)
        measurable_fst measurable_const
    unfold moment at hh
    rw [integral_map hx.aemeasurable hm.aestronglyMeasurable] at hh
    refine le_trans (le_of_eq (congrArg ((d:ℝ)*·) (integral_congr_ae ?_))) hh
    filter_upwards [hp'] with ω ho
    exact congrArg (upper τ) ho

end
end Transition.Band
#print axioms Transition.Band.posterior_bounds
