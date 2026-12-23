import Transition.SmallActivityBridgeLists
namespace Transition.Table
noncomputable section
open Classical P8Hardcore Finset Filter
open scoped Topology
set_option maxHeartbeats 1000000
variable {V : Type} {B : ℝ}
open Spread Local Band Empirical MeasureTheory
variable {m d : ℕ} {G : Graph m} {W : Type} [Fintype W] {N : V → Fin d → V}
  {p : W → ℝ} {π : W → V → Fin m} {o : V} {w : ℝ} {g : Field G} {R : State G → ℝ}

def flag (v : V) (x : Record V) : ℝ := if x.1 v [] then 1 else 0

theorem flag_continuous (v : V) : Continuous (flag v) :=
  continuous_occupied v (continuous_const (y:=(1:ℝ)))

theorem flag_eq (v : V) (x : Record V) : flag v x = 1 ↔ x.1 v [] = true := by
  cases h : x.1 v [] <;> simp [flag,h]

theorem free_eq (N : V → Fin d → V) (v : V) (x : Record V) :
    freeIndicator N v x = 1 ↔ legal N v x := by
  by_cases h : legal N v x <;> simp [freeIndicator,h]

theorem toggle_mem {A : Type} (J : SimpleGraph A) (X : State J) (i : A) :
    i ∈ (toggle J X i).val ↔ Available J X i := by
  by_cases hi : i ∈ X.val
  · have h : ¬Available J X i := fun hh => hh.1 hi
    simp [toggle,hi,eraseState,h]
  by_cases h : Available J X i
  · rw [toggle_insert J h]
    simp [insertState,h]
  simp [toggle,hi,h]

theorem flag_record {ρ : V → Fin m} (hρ : Covers N G ρ) (X : State G) (i : V) :
    flag i (shift i (record G g R ρ X)) = freeIndicator N i (record G g R ρ X) := by
  rw [shift_record,flag,freeIndicator,legal_record G hρ]
  change (if decide (ρ i ∈ (toggle G X (ρ i)).val) then (1:ℝ) else 0) = _
  simp only [decide_eq_true_eq,toggle_mem]

theorem support_record {ρ : V → Fin m} (hρ : Covers N G ρ) (hg : Legal G g)
    (X : State G) (i : V) :
    freeIndicator N i (record G g R ρ X) * (record G g R ρ X).2 i [] =
      (record G g R ρ X).2 i [] := by
  rw [freeIndicator,legal_record G hρ]
  by_cases h : Available G X (ρ i)
  · rw [if_pos h,one_mul]
  rw [if_neg h,zero_mul]
  change 0 = Spread.z G g R (ρ i) X
  simp [Spread.z,Spread.mark,hg _ _ h]

theorem preserves_other {T : SimpleGraph V} (hN : TreePorts T N) {ρ : V → Fin m}
    (hρ : Covers N G ρ) (X : State G) {i j : V} (hne : i ≠ j) {r : ℕ}
    (hi : ∃ q : T.Walk o i, q.length ≤ r)
    (hj : ∃ q : T.Walk o j, q.length ≤ r)
    (hroot : goodRoot G r (ρ o)) :
    (shift i (record G g R ρ X)).1 j [] = (record G g R ρ X).1 j [] := by
  have h : ρ j ≠ ρ i := fun hh => hne (cover_ball_inj hN hρ o r hroot hi hj hh.symm)
  rw [shift_record]
  change decide (ρ j ∈ (toggle G X (ρ i)).val) = decide (ρ j ∈ X.val)
  simp only [decide_eq_decide,toggle_outside _ _ _ _ h]
end
end Transition.Table
#print axioms Transition.Table.flag_record
#print axioms Transition.Table.support_record
#print axioms Transition.Table.preserves_other