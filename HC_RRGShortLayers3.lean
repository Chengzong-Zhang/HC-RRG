import Transition.LayerProfileProved
import Transition.FineSemantic
import Transition.FixedActivitySemantic

namespace HC_RRG
open Classical Finset Filter Real P8Hardcore Transition
noncomputable section
set_option maxHeartbeats 2000000

-- Revised B.5, only sigma=1 and exactly the m1 specified in the paper.
def ShortLayers : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∃ D : ℕ, ∀ d ≥ D,
    Relaxed.nativeWhp d (fun n G =>
      ∀ s : ℝ, 0 < s → Real.log (exp 1*d/s) = s/2 →
      let M := (n:ℝ)/d
      let m := ⌊(s-(d:ℝ)^(-(2/3):ℝ))*M⌋₊
      (∃ S : Finset (Fin n), G.IsIndepSet (↑S : Set (Fin n)) ∧ S.card = m) ∧
      ∀ β, Relaxed.Native51.critical d s 1 β →
      ∀ S : Finset (Fin n), G.IsIndepSet (↑S : Set (Fin n)) → S.card = m →
        ∀ b : ℝ, 0 ≤ b → b ≤ β+(d:ℝ)^(-0.1:ℝ) →
        ∀ j : ℕ, (j:ℝ) ≤ 5*M/Real.log d →
          let x := (j:ℝ)/M
          let W := (∑ X : State G with (X.val \ S).card = j,
            exp b ^ X.val.card)/(1+exp b)^S.card
          0 < W ∧ |Real.log W/M - (x*log (exp 1*d/x)+x*b
            -x^2/2+s*log ((1+exp (b-x))/(1+exp b)))| ≤ C*((d:ℝ)*Real.log d)^(-0.5:ℝ))

theorem nativeWhp_mono {d : ℕ} {A B : ∀ n : ℕ, Graph n → Prop}
    (h : Relaxed.nativeWhp d A) (hm : ∀ n G, A n G → B n G) :
    Relaxed.nativeWhp d B := by
  intro ε hε
  obtain ⟨M, hM⟩ := h ε hε
  refine ⟨M, fun n hn he hd => ?_⟩
  obtain ⟨hne,hprob⟩ := hM n hn he hd
  exact ⟨hne,hprob.trans (prob_mono (hm n))⟩

theorem shortLayers : ShortLayers := by
  obtain ⟨C,hC,D,hD⟩ := Relaxed.lemma52_semantic_proved
  refine ⟨C,hC,D,fun d hd => nativeWhp_mono (hD d hd).2 ?_⟩
  intro n G hg s hs hscale
  have h := hg s hs hscale true
  dsimp only [Bool.true_eq, if_true] at h
  obtain ⟨hS,hW⟩ := h
  refine ⟨hS,fun β hb S hIS hcard b hb0 hb1 j hj => ?_⟩
  simpa only [if_pos rfl, if_true, one_mul] using hW β hb S hIS hcard G (fun u v => by simp) b hb0 hb1 j hj

end
end HC_RRG
#print axioms HC_RRG.shortLayers
