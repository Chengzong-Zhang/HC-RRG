import Transition.GeometryVacancyFineEmpirical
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
variable {σ : ∀ k, Fin (m k) → Bool}
  {c : ∀ k, RandomCover N' v (F k) (σ k)}
  {b : Forward N'} {hl : 0 ≤ l}

def Regime (d : ℕ) := (∃ α, Wide d α) ∧ 100000000 ≤ L d ∧
  (∃ t b₁, Scale d t ∧ Turn d t b₁) ∧
  power d (-(jointKappa 1000/10)) ≤ 0.001 ∧
  (∀ l, 0 < l → l ≤ exp (5*log (L d)/L d) → l ≤ 1.05 ∧ l/(1+l) ≤ 0.5001)

theorem regime_eventually : ∀ᶠ d in atTop, Regime d := by
  obtain ⟨hα,hα',hk,_⟩ := exponents (by norm_num : (1:ℝ) ≤ 1000)
  filter_upwards [wide_eventually hα hα',large_degree,thresholds_proved,
    (neg_power_limit (by positivity : 0 < jointKappa 1000/10)).eventually
      (gt_mem_nhds (by norm_num : (0:ℝ)<0.001)),activity_large] with d w hd ht h hu
  obtain ⟨t,hs,_⟩ := ht.1
  obtain ⟨b₁,hb,_⟩ := ht.2 t hs
  exact ⟨⟨_,w⟩,hd.2,⟨t,b₁,hs,hb⟩,h.le,hu⟩

variable {T' : SimpleGraph V} {a : ∀ k, GraphCover T' v (F k) (σ k)}

theorem tree (r : Regime d) (ht : T'.IsTree)
    (hreg : ∀ w, (T'.neighborSet w).ncard = d)
    (hg : ∀ᶠ k in atTop, Event d (m k) (F k))
    (ha : WeakSpinLimit a ν)
    (hlow : 1/(2*(d:ℝ)) ≤ l) (hu : l ≤ exp (5*log (L d)/L d))
    (hG : TreeGibbs T' ν l) (hne : ¬TreeMarkovLaw T' d ν l) :
    0.999 ≤ l ∧ 0.4995 ≤ l/(1+l) ∧ l/(1+l) ≤ 0.5001 ∧
    ∃ (ψ : ℕ → ℕ) (x : (V → Bool) → Band.Star d) (p : ∀ k, Fin (m (ψ k)) → ℝ),
      Tendsto ψ atTop atTop ∧ Realization (m:=m ∘ ψ) (fun k => F (ψ k)) l ν v x p ∧
      ∃ (N : V → Fin d → V) (φ : ℕ → ℕ), TreePorts T' N ∧ StrictMono φ ∧
        ∀ᵐ ω ∂ν, Tendsto (fun k => msgStar N v ω l (2*φ k+2)) atTop (𝓝 (x ω)) := by
  obtain ⟨⟨α,w⟩,hL,⟨t,b₁,hs,hb⟩,hc,hmax⟩ := r
  have hd := w.hd
  have hpos := lt_of_lt_of_le (by positivity : (0:ℝ)<1/(2*(d:ℝ))) hlow
  obtain ⟨hu',hθ⟩ := hmax _ hpos hu
  obtain ⟨q,hq⟩ := reference_exists hd hpos
  have aq := anchor w hpos hu' hq
  obtain ⟨N,hN,b,hb'⟩ := regular_tree_shape ht hd hreg
  have hc' : CoverLimit N v (fun k => (a k).toCover hN) ν id :=
    ⟨read_measurable,fun S => tendsto_pi_nhds.mpr (ha.cylinder S)⟩
  have h := hN.gibbs_iff.mp hG
  have hne' : ¬Homogeneous b v ν l := fun hh => hne ((hh.raw hb' hpos).graph ht hN)
  have h₁ : 0.999 ≤ l := by
    by_contra! h₁
    have h₂ : l ≤ exp (b₁-power d (-(jointKappa 1000/10))) := by
      linarith only [hc,hb.1,h₁,add_one_le_exp (b₁-power d (-(jointKappa 1000/10)))]
    exact hne' (empirical_rigidity hd hL aq hs hb h₂ (hg.mono fun _ hk => hk.1) hb' hc' h)
  have h₂ : 0.4995 ≤ l/(1+l) := (le_div_iff₀ (by positivity)).mpr (by linarith)
  have hball := h.balls hb' hpos.le
  have hnc : ¬RootConstant N v ν l q := fun hh => hne'
    (homogeneous hc' hball hb' (hg.mono fun _ hk => hk.1.2) hq hh)
  obtain ⟨ψ,x,p,hψ,hp,φ,hφ,hlim⟩ := realize hd aq hg hc' hball hnc h₂ hθ
  exact ⟨h₁,h₂,hθ,ψ,x,p,hψ,hp,N,φ,hN,hφ,hlim⟩

end
end Transition.Field.Fine
#print axioms Transition.Field.Fine.tree
