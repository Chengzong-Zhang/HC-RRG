import Transition.GeometryVacancyFineNearLower
namespace Transition.Field.Fine.Refined
noncomputable section
open Real P8Hardcore Finset Classical Filter Vacancy Band MeasureTheory Empirical
open scoped Topology
attribute [local instance high] Small.stateFintype
set_option maxHeartbeats 4000000
variable {d : ℕ} {B δ s t D : ℝ}
  {n : ℕ → ℕ} {G : ∀ k, Graph (n k)} {b : ℕ → ℝ}
  {u : ∀ k, State (G k) → ℝ}

variable {v : ∀ k, State (G k) → ℝ}

theorem Sample.subseq (h : Sample d G b t u D) {φ : ℕ → ℕ} (hφ : StrictMono φ) :
    Sample (n:=n ∘ φ) d (fun k => G (φ k)) (b ∘ φ) t (fun k => u (φ k)) D :=
  ⟨fun k => h.positive (φ k),h.large.comp hφ.tendsto_atTop,fun k => h.regular (φ k),
   fun r => (h.localTree r).comp hφ.tendsto_atTop,hφ.tendsto_atTop.eventually h.good,
   h.limit.comp hφ.tendsto_atTop,fun k => h.norm (φ k),h.bound,fun k => h.energy (φ k)⟩

theorem Sample.compact (w : Sample d G b t u D) :
    ∃ y, y ∈ Set.Icc (0:ℝ) d ∧ ∃ φ : ℕ → ℕ, StrictMono φ ∧
      Tendsto (fun k => expectation (G (φ k)) d (b (φ k)) (u (φ k))) atTop (𝓝 y) := by
  refine isCompact_Icc.tendsto_subseq (x:=fun k => expectation (G k) d (b k) (u k)) ?_
  intro k
  unfold expectation mean
  constructor
  · apply sum_nonneg
    exact fun X _ => mul_nonneg ((w.prob k).1 X) (by unfold fraction; positivity)
  · refine (sum_le_sum fun X _ =>
      mul_le_mul_of_nonneg_left (w.fraction_le k X) ((w.prob k).1 X)).trans_eq ?_
    rw [← sum_mul,(w.prob k).2,one_mul]

theorem compact_pair (q : Degree d) (r : Regime d) (hs : Scale d s)
    (hl : 0 ≤ t) (hu : t ≤ B) (hr : rangeChoice d B δ)
    (w : Sample d G b t u D) (w' : Sample d G b t v D)
    (hrare : rare d G b v) :
    ∃ (φ : ℕ → ℕ) (y z : ℝ), StrictMono φ ∧ Tendsto (b ∘ φ) atTop (𝓝 t) ∧
      Tendsto (fun k => expectation (G (φ k)) d (b (φ k)) (u (φ k))) atTop (𝓝 y) ∧
      Tendsto (fun k => expectation (G (φ k)) d (b (φ k)) (v (φ k))) atTop (𝓝 z) ∧
      profileLimit d s t δ y z := by
  obtain ⟨y,_,φ,hφ,hy⟩ := w.compact
  obtain ⟨z,_,ψ,hψ,hz⟩ := (w'.subseq hφ).compact
  have ha := hφ.comp hψ
  have h₁ := (w.subseq hφ).upper q r hs hl hu hr hy
  unfold rare at hrare
  have h₂ := (w'.subseq ha).lower q r hs hl hu hr hz (hrare.comp ha.tendsto_atTop)
  exact ⟨φ ∘ ψ,y,z,ha,w.limit.comp ha.tendsto_atTop,hy.comp hψ.tendsto_atTop,hz,h₁,h₂⟩

end
end Transition.Field.Fine.Refined
#print axioms Transition.Field.Fine.Refined.compact_pair
