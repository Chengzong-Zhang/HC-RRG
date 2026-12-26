import Transition.RelaxedAnchorPair
import Transition.RelaxedLemma
import Transition.FixedActivitySemantic

namespace HC_RRG
open Classical Finset Filter Real P8Hardcore Transition
noncomputable section
universe u
set_option maxHeartbeats 1600000

-- Revised A.1: actual independent sets in the original simple graph.
def TwoAnchors : Prop :=
  ∀ᶠ d : ℕ in atTop, Native11.graphEvent d fun n G =>
    ∀ s : ℝ, 0 < s → Real.log (Real.exp 1*d/s) = s/2 →
      let m := ⌊(s-(d:ℝ)^(-0.33:ℝ))*((n:ℝ)/d)⌋₊
      ∃ S T : State G, S.val.card = m ∧ T.val.card = m ∧
        ((S.val ∩ T.val).card:ℝ) < (m:ℝ)/20

theorem twoAnchors : TwoAnchors := by
  filter_upwards [Relaxed.separated_proved] with d hd
  apply Native11.graphEvent_mono hd
  intro n G h s hs he
  obtain ⟨S,T,hS,hT,hST⟩ := h s ⟨hs,he⟩
  refine ⟨S,T,hS,hT,?_⟩
  have hh : (20:ℝ)*(S.val ∩ T.val).card < (Relaxed.coarseSize n d s:ℝ) := by exact_mod_cast hST
  change ((S.val ∩ T.val).card:ℝ) < (Relaxed.coarseSize n d s:ℝ)/20
  linarith

-- Revised B.2. The initial extra sites appear inside the conditioning event
-- and the order reverses on the entire exterior, not only the neighborhood.
def RelaxedExit : Prop :=
  ∀ {V : Type u} [Fintype V] (G H : SimpleGraph V) (S : State G),
    (∀ i j, H.Adj i j ↔ G.Adj i j ∧ (i ∈ S.val ∨ j ∈ S.val)) →
    ∀ z : V → ℝ, (∀ i, 0 < z i) →
    ∀ (E D : Finset V → Prop),
    (∀ X Y : State H, Y.val ∩ S.val ⊆ X.val →
      (∀ i ∈ X.val, i ∉ S.val → i ∈ Y.val) → E Y.val → E X.val) →
    (∀ Y : State H, D Y.val → E Y.val) →
    (∀ X Y : State H, E X.val → ¬ E Y.val →
      (∃ i, X.val.erase i = Y.val.erase i) → D X.val) →
    ∀ X : State G, S.val ⊆ X.val →
    0 < LiteralExit.prob H z (fun Y => E Y ∧ X.val \ S.val ⊆ Y) →
    ∀ t : ℕ,
      (∑ w : Fin (t+1) → State G, if w 0 = X ∧ ∃ j, ¬ E (w j).val then
        ∏ i : Fin t, LiteralExit.kernel G z (w i.castSucc) (w i.succ) else 0) ≤
          t * LiteralExit.prob H z D /
            LiteralExit.prob H z (fun Y => E Y ∧ X.val \ S.val ⊆ Y)

theorem relaxedExit : RelaxedExit.{u} := by
  intro V inst G H S hH z hz E D he _ hd X hs hm t
  have heq : H = Relaxed.graph G S := by
    ext i j
    exact hH i j
  subst H
  rw [← LiteralExit.prob_eq] at hm
  have hh := Relaxed.conditioned_exterior G S hz
    (E:=fun Y => E Y.val) (D:=fun Y => D Y.val)
    (fun A B ho => he A B
      (fun i hi => ho.1 i (mem_inter.mp hi).2 (mem_inter.mp hi).1)
      (fun i hi hn => ho.2 i ⟨hn,Or.inl rfl⟩ hi))
    (fun A B ha hb hp => hd A B ha hb
      (LiteralExit.erasure _ _ hz A B (fun e => hb (e ▸ ha)) hp)) t X hs hm
  rw [ExitPath.leave_product,LiteralExit.clock_eq G z hz,
    LiteralExit.prob_eq (Relaxed.graph G S) z D,
    LiteralExit.prob_eq (Relaxed.graph G S) z (fun Y => E Y ∧ X.val \ S.val ⊆ Y)] at hh
  refine le_trans (le_of_eq ?_) hh
  refine sum_congr rfl fun w _ => ?_
  by_cases hw : w 0 = X ∧ ∃ j, ¬ E (w j).val <;>
    simp only [Function.comp_apply,Relaxed.embed,hw,if_true,if_false]

end
end HC_RRG

#print axioms HC_RRG.twoAnchors
#print axioms HC_RRG.relaxedExit
