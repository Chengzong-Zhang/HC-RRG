import Transition.GeometryVacancyFieldSpecs
import Transition.GeometryVacancyFieldCoarseSemantic
import Transition.RateBandRoot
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
variable {T : SimpleGraph V}

theorem access (ht : T.IsTree) (hN : TreePorts T N) (v w : V) :
    ∃ k, w ∈ Band.radius N k v := by
  obtain ⟨p⟩ := ht.1 v w
  exact ⟨p.length,(radius_path hN _ _ _).mpr ⟨p,le_rfl⟩⟩

theorem Desc.path (ht : T.IsTree) (hN : TreePorts T N) {p u z : V} (h : Desc N p u z)
    (hadj : T.Adj p u) :
    ∃ r : T.Walk u z, (SimpleGraph.Walk.cons hadj r).IsPath := by
  induction h with
  | start p u => exact ⟨.nil,by simp [SimpleGraph.Walk.cons_isPath_iff,hadj.ne]⟩
  | step p u j z hn _ ih =>
    obtain ⟨r,hr⟩ := ih (hN.adj u j)
    exact ⟨.cons (hN.adj u j) r,prepend_path ht.2 hadj _ hr
      (by simpa only [SimpleGraph.Walk.getVert_cons_succ,SimpleGraph.Walk.getVert_zero] using hn)⟩

theorem TreeMarkov.graph (ht : T.IsTree) (hN : TreePorts T N) (h : TreeMarkov N v ν l) :
    TreeMarkovLaw T d ν l := by
  obtain ⟨q,hq,hu,he,h⟩ := h
  refine ⟨q,hq,hu,he,?_⟩
  intro w
  obtain ⟨h₁,h₂⟩ := h w (access ht hN _ _)
  refine ⟨h₁,?_⟩
  intro u hadj S hw hs y c
  obtain ⟨i,rfl⟩ := hN.complete w u hadj
  apply h₂ i S hw _ y c
  intro z hz
  refine ⟨access ht hN _ _,?_⟩
  intro hh
  obtain ⟨r,hr⟩ := hh.path ht hN hadj
  exact hs z hz r hr

end
end Transition.Field
#print axioms Transition.Field.TreeMarkov.graph
