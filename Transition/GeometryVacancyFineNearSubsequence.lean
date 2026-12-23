import Transition.GeometryVacancyFineNearModePair
namespace Transition.Field.Fine.Refined
noncomputable section
open Real P8Hardcore Finset Classical Filter Vacancy Band MeasureTheory Empirical
open scoped Topology
attribute [local instance high] Small.stateFintype
set_option maxHeartbeats 4000000
variable {d : ℕ} {B δ s t D : ℝ}
  {n : ℕ → ℕ} {G : ∀ k, Graph (n k)} {b : ℕ → ℝ}
  {u : ∀ k, State (G k) → ℝ}

variable {P : ∀ k, Graph k → Prop}

theorem mode_subsequence (q : Degree d) (r : Regime d) (hs : Scale d s)
    (hr : rangeChoice d B δ) (hP : Exclusion d P) :
    ProfileSubsequence d s B δ P := by
  intro n hn b p z h
  have hb (k) := (h k).1
  choose F hF hgap hh using fun k => (h k).2
  choose f hf hnorm he hp hz using hh
  have hmode (k) : Mode d (F k) (b k) (f k) := ⟨hnorm k,hf k,he k,hgap k⟩
  obtain ⟨t,ht,φ,hφ,hl⟩ := isCompact_Icc.tendsto_subseq (x:=b)
    (s:=Set.Icc (0:ℝ) B) (fun i => ⟨(hb i).1.le,(hb i).2⟩)
  obtain ⟨ψ,y,w,hψ,ht',hy,hw,hw'⟩ := occupation_pair (n:=n ∘ φ) (G:=fun k => F (φ k))
    (u:=fun k => f (φ k)) q r hs hr hP (hn.comp hφ.tendsto_atTop)
    (fun k => hF (φ k)) hl (fun k => hb (φ k)) (fun k => hmode (φ k))
  have h₁ (i) := hP.1 _ _ (hF i)
  have h₂ (i) := mode_pair (F i) (h₁ i).2.2.2.2 (d:=d)
    (fun j => ((h₁ i).1.1.2 j).le) (hr.bound (hb i).2) (hmode i)
  refine ⟨φ ∘ ψ,t,y,w,hφ.comp hψ,ht',hy.congr ?_,hw.congr ?_,hw'⟩
  · exact fun k => ((hp _).trans (h₂ (φ (ψ k))).2.2.2.1).symm
  · exact fun k => ((hz _).trans (h₂ (φ (ψ k))).2.2.2.2).symm

theorem profile_input
    (h : ∀ᶠ d in atTop, ∃ P, Exclusion d P ∧
      WithHighProbabilityDegree d (fun n G => P n G ∧ 1/(2*(n:ℝ)^2) ≤ gap G 1)) :
    SpectralProfileInput (jointKappa 1000/10) := by
  filter_upwards [degree_large,Fine.regime_eventually,h] with d q r he
  obtain ⟨P,hP,hg⟩ := he
  intro s b hs _
  exact ⟨P,hg,mode_subsequence q r hs (Or.inl ⟨rfl,rfl⟩) hP,
    mode_subsequence q r hs (Or.inr ⟨rfl,rfl⟩) hP⟩

end
end Transition.Field.Fine.Refined
#print axioms Transition.Field.Fine.Refined.mode_subsequence
#print axioms Transition.Field.Fine.Refined.profile_input
