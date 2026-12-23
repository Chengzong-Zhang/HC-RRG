import Transition.FineExposure
import Transition.RelaxedFiberTransfer

namespace Transition.Relaxed
noncomputable section
open Classical P8Hardcore Finset Filter Real

theorem short_anchor_profiles_proved : ShortAnchorProfiles :=
  short_anchor_profiles_of_mesh (fine_mesh_of_parts fine_upper_proved
    (fine_lower_of_fibers fine_fibers_proved))

private theorem same_exterior_card {V : Type} (a b : DecidableEq V) (X S : Finset V) :
    (@SDiff.sdiff _ (@Finset.instSDiff V a) X S).card =
      (@SDiff.sdiff _ (@Finset.instSDiff V b) X S).card := by
  rw [Subsingleton.elim a b]

/-- The short layer estimate interpreted directly as partition weights on
either of the two graphs, for every independent set of the specified size. -/
def ShortAnchorProfilesSemantic : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ᶠ d : ℕ in atTop, WithHighProbabilityDegree d fun n G =>
    ∀ s, Scale d s → ∀ β, ∀ σ : Bool, (if σ then Turn d s β else RelaxTurn d s β) →
      ∀ S : State G,
        S.val.card = ⌊(s-(if σ then power d (-(2/3)) else zeta d/L d))*N n d⌋₊ →
        ∀ H : Graph n,
          (∀ u v, H.Adj u v ↔ G.Adj u v ∧ (σ = true ∨ u ∈ S.val ∨ v ∈ S.val)) →
          ∀ b : ℝ, 0 ≤ b → b ≤ β+power d (-0.1) →
          ∀ j : ℕ, (j:ℝ) ≤ 5*N n d/L d →
            let x := (j:ℝ)/N n d
            let Z := (∑ X : State H with (X.val \ S.val).card = j,
              exp b ^ X.val.card)/(1+exp b)^S.val.card
            0 < Z ∧
              |Real.log Z/N n d - (x*log (exp 1*d/x)+x*b
                -(if σ then (1:ℝ) else 0)*x^2/2+s*log ((1+exp (b-x))/(1+exp b)))| ≤
              C*zeta d

theorem short_anchor_profiles_semantic_of (hp : ShortAnchorProfiles) :
    ShortAnchorProfilesSemantic := by
  obtain ⟨C,hC,hp⟩ := hp
  refine ⟨C,hC,?_⟩
  filter_upwards [hp,large_degree] with d hd hd'
  refine whp_pair hd hd ?_
  intro n _ G hG _ s hs β σ hβ S hS H hH b hb hu j hj
  have h : shortAnchorProfile G d s σ β C := by
    cases σ
    · exact (hG s hs β).2 hβ
    · exact (hG s hs β).1 hβ
  have he := h S hS b hb hu j hj
  have hZ : W G S σ j (exp b) =
      (∑ X : State H with (X.val \ S.val).card = j, exp b ^ X.val.card)/
        (1+exp b)^S.val.card := by
    rw [W_layer G S σ H hH j (by positivity)]
    simp only [layerWeight,weight,prod_const]
    apply congrArg (· / ((1+exp b)^S.val.card))
    refine sum_congr ?_ (fun _ _ => rfl)
    ext X
    simp only [mem_filter,mem_univ,true_and]
    exact Iff.of_eq (congrArg (· = j) (same_exterior_card _ _ _ _))
  rw [hZ] at he
  let x := (j:ℝ)/N n d
  have hx : 0 ≤ x := by dsimp [x,N]; positivity
  have hF : layerProfile d s (if σ then 1 else 0) x b =
      x*log (exp 1*d/x)+x*b-(if σ then (1:ℝ) else 0)*x^2/2+
        s*log ((1+exp (b-x))/(1+exp b)) := by
    by_cases h0 : x = 0
    · rw [h0]
      simp [layerProfile,soft,show 1+exp b ≠ 0 by positivity]
    · exact layerProfile_eq hd'.1 _ _ _ _ (lt_of_le_of_ne hx (Ne.symm h0))
  exact ⟨he.1,hF ▸ he.2⟩

theorem short_anchor_profiles_semantic_proved : ShortAnchorProfilesSemantic :=
  short_anchor_profiles_semantic_of short_anchor_profiles_proved

end

end Transition.Relaxed

#print axioms Transition.Relaxed.short_anchor_profiles_proved
#print axioms Transition.Relaxed.short_anchor_profiles_semantic_proved
