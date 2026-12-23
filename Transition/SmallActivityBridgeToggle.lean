import Transition.SmallActivityBridgeRecord
import Transition.SmallActivityBridgeJoint
namespace Transition.Table
noncomputable section
open Classical P8Hardcore Finset Filter
open scoped Topology
set_option maxHeartbeats 1000000
variable {V : Type} {B : ℝ}
open Spread Local Band Empirical
section
variable {A : Type} (G : SimpleGraph A)

def toggle (X : State G) (i : A) : State G :=
  if i ∈ X.val then eraseState G X i
  else if h : Available G X i then insertState G X i h else X

theorem toggle_insert {X : State G} {i : A} (hi : Available G X i) :
    toggle G X i = insertState G X i hi := by
  rw [toggle,if_neg hi.1,dif_pos hi]

theorem toggle_twice (X : State G) (i : A) :
    toggle G (toggle G X i) i = X := by
  by_cases hi : i ∈ X.val
  · have hrestore : insert i (eraseState G X i).val = X.val := insert_erase hi
    have h : Available G (eraseState G X i) i := by
      refine ⟨by simp [eraseState],?_⟩
      rw [hrestore]
      exact X.property
    rw [show toggle G X i = eraseState G X i by rw [toggle,if_pos hi],toggle_insert G h]
    exact Subtype.ext (insert_erase hi)
  by_cases h : Available G X i
  · rw [toggle_insert G h,toggle,if_pos (show i ∈ (insertState G X i h).val from mem_insert_self _ _),eraseState_insert]
  rw [show toggle G X i = X by simp [toggle,hi,h]]
  simp [toggle,hi,h]

end
variable {m : ℕ} (G : Graph m)

def run (π : V → Fin m) (X : State G) (L : List V) :=
  L.foldl (fun Y v => toggle G Y (π v)) X

def record (g : Field G) (R : State G → ℝ) (π : V → Fin m) (X : State G) : Record V :=
  (fun v L => decide (π v ∈ (run G π X L).val),
    fun v L => Spread.z G g R (π v) (run G π X L))

def shift (v : V) (x : Record V) : Record V :=
  (fun i L => x.1 i (v::L),fun i L => x.2 i (v::L))

theorem shift_continuous (v : V) : Continuous (shift v) := by
  unfold shift
  fun_prop

theorem shift_record (g : Field G) (R : State G → ℝ) (π : V → Fin m) (X : State G) (v : V) :
    shift v (record G g R π X) = record G g R π (toggle G X (π v)) := rfl

theorem record_bound {a M w : ℝ} (ha : 0 < a) (hw : a ≤ w)
    (g : Field G) (R : State G → ℝ) (hM : 0 ≤ M) (hf : Diffuse G (fun _ => w) g R M)
    (π : V → Fin m) (X : State G) : Bounded (Real.sqrt (M/a)) (record G g R π X) := by
  intro v L
  have h := z_bound G (fun _ => w) g R hM hf (run G π X L) (π v)
  refine (Real.le_sqrt (abs_nonneg _) (div_nonneg hM ha.le)).mpr ?_
  rw [sq_abs,le_div_iff₀ ha,mul_comm]
  exact (mul_le_mul_of_nonneg_right hw (sq_nonneg _)).trans h

def legal {d : ℕ} (N : V → Fin d → V) (v : V) (x : Record V) :=
  x.1 v [] = false ∧ ∀ j, x.1 (N v j) [] = false

theorem legal_record {d : ℕ} {N : V → Fin d → V} {π : V → Fin m} (hπ : Covers N G π)
    (g : Field G) (R : State G → ℝ) (X : State G) (v : V) :
    legal N v (record G g R π X) ↔ Available G X (π v) := by
  change (decide (π v ∈ X.val) = false ∧ Band.available N v (coverSpin π X)) ↔ _
  rw [decide_eq_false_iff_not,cover_available hπ]
  exact ⟨fun h => by simpa only [eraseState_of_absent _ _ _ h.1] using h.2,
    fun h => ⟨h.1,by rwa [eraseState_of_absent _ _ _ h.1]⟩⟩
end
end Transition.Table
#print axioms Transition.Table.record_bound
#print axioms Transition.Table.legal_record
#print axioms Transition.Table.toggle_twice