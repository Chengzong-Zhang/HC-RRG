import Transition.CoarseExposure
import Transition.RelaxedFiberTransfer

namespace Transition.Relaxed
noncomputable section
open Classical P8Hardcore Finset Filter Real

theorem profile41_proved : Profile41 := profile41_of_fibers coarse_fibers_proved

private theorem card_sdiff_inst {V : Type*} (a b : DecidableEq V) (X S : Finset V) :
    (@SDiff.sdiff _ (@Finset.instSDiff V a) X S).card =
      (@SDiff.sdiff _ (@Finset.instSDiff V b) X S).card := by
  rw [Subsingleton.elim a b]

/-- §4's profile computed from the independent sets of the two actual
graphs and the normalized homogeneous partition weight. -/
def Profile41Semantic : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ᶠ d : ℕ in atTop,
    WithHighProbabilityDegree d fun n G =>
      ∀ s, Scale d s → ∀ σ : Bool, ∀ S : State G,
        S.val.card = ⌊(s-power d (-0.33))*N n d⌋₊ →
        ∀ H : Graph n,
          (∀ u v, H.Adj u v ↔ G.Adj u v ∧ (σ = true ∨ u ∈ S.val ∨ v ∈ S.val)) →
          ∀ z : ℝ, 1 ≤ z → z ≤ 1.05 → ∀ j : ℕ, (j:ℝ) ≤ 0.09*N n d →
            let a := (j:ℝ)/N n d
            let Z := (∑ X : State H with (X.val \ S.val).card = j, z^X.val.card)/(1+z)^S.val.card
            0 < Z ∧
              |Real.log Z/N n d - (a*log (exp 1*d/a)+a*log z
                -(if σ then (1:ℝ) else 0)*a^2/2+s*log ((1+exp (log z-a))/(1+z)))| ≤
              C*power d (-0.302)

theorem profile41_semantic_of (hp : Profile41) : Profile41Semantic := by
  obtain ⟨C,hC,hp⟩ := hp
  refine ⟨C,hC,?_⟩
  filter_upwards [hp,large_degree] with d hd hd'
  intro ε hε
  obtain ⟨m,hm⟩ := hd ε hε
  refine ⟨m,fun n hn he hdn => (hm n hn he hdn).trans (prob_mono ?_)⟩
  intro G hG s hs σ S hS H hH z hz₁ hz' j hj
  have hz : 0 < z := by linarith
  have h := hG s hs σ S hS (log z) (log_nonneg hz₁)
    (log_le_log hz hz') j hj
  have hZ : W G S σ j (exp (log z)) =
      (∑ X : State H with (X.val \ S.val).card = j, z^X.val.card)/(1+z)^S.val.card := by
    rw [exp_log hz, W_layer G S σ H hH j (by positivity)]
    simp only [layerWeight,weight,prod_const]
    apply congrArg (· / ((1+z)^S.val.card))
    exact sum_congr (by
      ext X
      simp only [mem_filter, mem_univ, true_and]
      exact Iff.of_eq (congrArg (· = j) (card_sdiff_inst _ _ _ _)))
      (fun _ _ => rfl)
  rw [hZ] at h
  let a := (j:ℝ)/N n d
  have ha : 0 ≤ a := by dsimp [a,N]; positivity
  have hF : layerProfile d s (if σ then 1 else 0) a (log z) =
      a*log (exp 1*d/a)+a*log z
        -(if σ then (1:ℝ) else 0)*a^2/2+s*log ((1+exp (log z-a))/(1+z)) := by
    by_cases h₀ : a = 0
    · rw [h₀]
      simp [layerProfile,soft,exp_log hz,show 1+z ≠ 0 by positivity]
    · rw [layerProfile_eq hd'.1 _ _ _ _ (lt_of_le_of_ne ha (Ne.symm h₀)),exp_log hz]
  exact ⟨h.1, hF ▸ h.2⟩

theorem profile41_semantic_proved : Profile41Semantic :=
  profile41_semantic_of profile41_proved

end
end Transition.Relaxed

#print axioms Transition.Relaxed.profile41_proved
#print axioms Transition.Relaxed.profile41_semantic_proved
