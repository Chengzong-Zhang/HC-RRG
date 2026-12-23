import Transition.RelaxedJoint
import Transition.ExitProduct
namespace Transition
open P8Hardcore Finset ExitPath Relaxed
noncomputable section
open Classical
universe u

/-- R2, 923–939. The two orders use the same S and the same activity vector.
When wide is false, only the neighborhood is reversed. When true, X must be S. -/
def Lemma42 : Prop :=
  ∀ {V : Type u} [Fintype V] (G : SimpleGraph V) (S : State G) (z : V → ℝ),
    (∀ i, 0 < z i) → ∀ (wide : Bool) (E D : State (graph G S) → Prop),
    Increasing G S wide E → 0 < mass (hardCore (graph G S) z) E →
    (∀ y, D y → E y) → Boundary (bath (graph G S) z) E D →
    ∀ (X : State G), S.val ⊆ X.val → (wide = true → X = S) → ∀ n : ℕ,
      leave (bath G z) (E ∘ embed G S) n X ≤
        n * mass (hardCore (graph G S) z) D / mass (hardCore (graph G S) z) E

theorem lemma42_proved : Lemma42.{u} := by
  intro V inst G S z hz wide E D he hm _ hd X hs hw n
  exact ordered_exit G S wide hz he hd (fun _ h => h) hm n X (fun y _ => start G S X wide hs hw y)

namespace LiteralExit
variable {V : Type u} [Fintype V] (G : SimpleGraph V) (z : V → ℝ)

/-- The clock is the mean of conditional laws on the fibers of erasure. -/
def kernel (X Y : State G) :=
  if Fintype.card V = 0 then pointMass X Y else
    (∑ i, siteKernel G z i X Y) / (Fintype.card V : ℝ)

def prob (E : Finset V → Prop) :=
  ∑ X : State G with E X.val, (∏ i ∈ X.val, z i) / (∑ Y : State G, ∏ i ∈ Y.val, z i)

theorem clock_eq (hz : ∀ i, 0 < z i) : bath G z = kernel G z :=
  funext fun X => funext fun Y => bath_law G hz X Y

theorem prob_eq (E : Finset V → Prop) :
    mass (hardCore G z) (fun X => E X.val) = prob G z E := by
  rw [prob,sum_filter]
  rfl

theorem erasure (hz : ∀ i, 0 < z i) (X Y : State G) (hne : X ≠ Y)
    (hp : 0 < bath G z X Y) : ∃ i : V, X.val.erase i = Y.val.erase i := by
  by_contra! hn
  have h (i : V) : Y ∉ siteFiber G i X := by
    intro hy
    exact hn i (congrArg Subtype.val (mem_filter.mp hy).2.symm)
  rw [bath_law G hz] at hp
  simp [siteKernel,h,pointMass,hne] at hp
end LiteralExit

/-- Independent statement using a graph characterized edge by edge, raw sets,
single-coordinate departures, and the sum of trajectory products. -/
def Lemma42Semantic : Prop :=
  ∀ {V : Type u} [Fintype V] (G H : SimpleGraph V) (S : State G),
    (∀ i j, H.Adj i j ↔ G.Adj i j ∧ (i ∈ S.val ∨ j ∈ S.val)) →
    ∀ (z : V → ℝ), (∀ i, 0 < z i) →
    ∀ (wide : Bool) (E D : Finset V → Prop),
    (∀ X Y : State H, Y.val ∩ S.val ⊆ X.val →
      (∀ i ∈ X.val, i ∉ S.val → (wide = true ∨ ∃ j ∈ S.val, G.Adj i j) → i ∈ Y.val) →
      E Y.val → E X.val) →
    0 < LiteralExit.prob H z E →
    (∀ Y : State H, D Y.val → E Y.val) →
    (∀ X Y : State H, E X.val → ¬ E Y.val → (∃ i, X.val.erase i = Y.val.erase i) → D X.val) →
    ∀ (X : State G), S.val ⊆ X.val → (wide = true → X = S) → ∀ n : ℕ,
      (∑ w : Fin (n+1) → State G, if w 0 = X ∧ ∃ j, ¬ E (w j).val then
        ∏ i : Fin n, LiteralExit.kernel G z (w i.castSucc) (w i.succ) else 0) ≤
          n * LiteralExit.prob H z D / LiteralExit.prob H z E

theorem lemma42_semantic (h : Lemma42.{u}) : Lemma42Semantic.{u} := by
  intro V inst G H S hH z hz wide E D he hm hd hb X hs hw n
  have heq : H = graph G S := by
    ext i j
    exact hH i j
  subst H
  rw [← LiteralExit.prob_eq] at hm
  have hh := h G S z hz wide (fun Y => E Y.val) (fun Y => D Y.val)
    (fun A B ho => he A B (fun i hi => ho.1 i (mem_inter.mp hi).2 (mem_inter.mp hi).1)
      (fun i hi hn hr => ho.2 i ⟨hn,hr⟩ hi))
    hm hd (fun A B ha hb' hp => hb A B ha hb'
      (LiteralExit.erasure _ _ hz A B (fun e => hb' (e ▸ ha)) hp)) X hs hw n
  rw [leave_product,LiteralExit.clock_eq G z hz, LiteralExit.prob_eq, LiteralExit.prob_eq] at hh
  refine le_trans (le_of_eq ?_) hh
  refine sum_congr rfl fun w _ => ?_
  by_cases hw' : w 0 = X ∧ ∃ j, ¬ E (w j).val <;> simp only [Function.comp_apply,embed,hw',if_true,if_false]

theorem lemma42_semantic_proved : Lemma42Semantic.{u} := lemma42_semantic lemma42_proved
end
end Transition
