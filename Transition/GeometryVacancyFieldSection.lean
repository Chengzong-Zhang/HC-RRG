import Transition.GeometryVacancyFieldTree
namespace Transition
noncomputable section
open Real Finset Classical Filter MeasureTheory Band Field
open scoped Topology

/-- R2 Theorem 6.1 and Lemma 6.2, on the same graph events and with the
same absolute exponent, for every weak empirical limit on an ordinary
infinite regular tree. -/
theorem coarse_section_proved : CoarseSection := by
  obtain ⟨z,hz,D,hD⟩ := coarse_rigidity_semantic_proved
  refine ⟨z,hz,D,?_⟩
  intro d hd
  obtain ⟨hpos,hthreshold,he,h⟩ := hD d hd
  refine ⟨FieldEvent d,⟨hpos,hthreshold,he⟩,?_,?_⟩
  · intro V _ T o ht hreg n G hg s c ν hν hlim l hlow hG t b₁ hs hb hact
    obtain ⟨N,hN,b,hb'⟩ := regular_tree_shape ht hpos hreg
    have h₀ := h V N o b hb' n G hg s (fun k => (c k).toCover hN) ν hν
      (fun S => tendsto_pi_nhds.mpr fun y => by
        simpa only [funext_iff,GraphCover.toCover,RandomCover.freq,readSpin,Function.comp_apply]
          using hlim.cylinder S y) t hs l hlow (hN.gibbs_iff.mp hG)
    exact (h₀.2 b₁ hb hact).graph ht hN
  · intro V _ T o ht hreg n G hg s c ν hν hlim l hlow hG hu hne t hs
    obtain ⟨N,hN,b,hb'⟩ := regular_tree_shape ht hpos hreg
    have h₀ := h V N o b hb' n G hg s (fun k => (c k).toCover hN) ν hν
      (fun S => tendsto_pi_nhds.mpr fun y => by
        simpa only [funext_iff,GraphCover.toCover,RandomCover.freq,readSpin,Function.comp_apply]
          using hlim.cylinder S y) t hs l hlow (hN.gibbs_iff.mp hG)
    exact h₀.1 hu (fun hh => hne (hh.graph ht hN))

theorem theorem61_proved : Theorem61 := by
  obtain ⟨z,hz,D,hD⟩ := coarse_section_proved
  refine ⟨z,hz,D,fun d hd => ?_⟩
  obtain ⟨E,h₁,h₂,_⟩ := hD d hd
  exact ⟨E,h₁,h₂⟩

theorem lemma62_proved : Lemma62 := by
  obtain ⟨z,hz,D,hD⟩ := coarse_section_proved
  refine ⟨z,hz,D,fun d hd => ?_⟩
  obtain ⟨E,h₁,_,h₂⟩ := hD d hd
  exact ⟨E,h₁,h₂⟩

end
end Transition
#print axioms Transition.coarse_section_proved
#print axioms Transition.theorem61_proved
#print axioms Transition.lemma62_proved
