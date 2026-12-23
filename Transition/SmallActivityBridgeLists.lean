import Transition.SmallActivityBridgeClosed
namespace Transition.Table
noncomputable section
open Classical P8Hardcore Finset Filter
open scoped Topology
set_option maxHeartbeats 1000000
variable {V : Type} {B : ℝ}
open Spread Local Band Empirical MeasureTheory
variable {m d : ℕ} {G : Graph m} {W : Type} [Fintype W] {N : V → Fin d → V}
  {p : W → ℝ} {π : W → V → Fin m} {o : V} {w : ℝ} {g : Field G} {R : State G → ℝ}

def after (L : List V) (x : Record V) : Record V :=
  (fun j M => x.1 j (L ++ M),fun j M => x.2 j (L ++ M))

theorem after_continuous (L : List V) : Continuous (after L) := by unfold after;fun_prop

theorem after_record (ρ : V → Fin m) (X : State G) (L : List V) :
    after L (record G g R ρ X) = record G g R ρ (run G ρ X L) := by
  simp only [after,record,run,List.foldl_append]

theorem after_twice (ρ : V → Fin m) (X : State G) (L : List V) (u : V) :
    shift u (shift u (after L (record G g R ρ X))) = after L (record G g R ρ X) := by
  rw [after_record,shift_record,shift_record,toggle_twice]

theorem toggle_outside {A : Type} (J : SimpleGraph A) (X : State J) (i j : A)
    (h : i ≠ j) : i ∈ (toggle J X j).val ↔ i ∈ X.val := by
  unfold toggle
  split_ifs <;> simp [eraseState,insertState,h]

theorem run_outside (ρ : V → Fin m) (X : State G) (L : List V) (i : Fin m)
    (h : ∀ u ∈ L, i ≠ ρ u) : i ∈ (run G ρ X L).val ↔ i ∈ X.val := by
  induction L generalizing X with
  | nil => rfl
  | cons a L ih =>
    exact (ih (toggle G X (ρ a)) (fun j hj => h j (List.mem_cons_of_mem _ hj))).trans
      (toggle_outside _ _ _ _ (h a List.mem_cons_self))

def Identical (L M : List V) (x : Record V) :=
  ∀ i ∈ L ++ M, x.1 i L = x.1 i M

theorem list_identity (ρ : V → Fin m) (X : State G) (L M : List V)
    (h : Identical L M (record G g R ρ X)) :
    after L (record G g R ρ X) = after M (record G g R ρ X) := by
  rw [after_record,after_record]
  apply congrArg (record G g R ρ)
  apply Subtype.ext
  ext i
  by_cases hi : ∃ u ∈ L ++ M, i = ρ u
  · obtain ⟨u,hu,rfl⟩ := hi
    simpa only [record,decide_eq_decide] using h u hu
  push_neg at hi
  rw [run_outside ρ X L i (fun u hu => hi u (List.mem_append.mpr (Or.inl hu))),
    run_outside ρ X M i (fun u hu => hi u (List.mem_append.mpr (Or.inr hu)))]

theorem identity_closed (L M : List V) :
    IsClosed {x : Record V | Identical L M x → after L x = after M x} := by
  let S := (L++M).toFinset
  let f (x : Record V) := fun i : ↑S => (x.1 i L,x.1 i M)
  have hf : Continuous f := by unfold f;fun_prop
  let D := {y : ↑S → Bool × Bool | ∀ i, (y i).1 = (y i).2}
  have hu : IsOpen {x : Record V | Identical L M x} := by
    have h : {x : Record V | Identical L M x} = f ⁻¹' D := by
      ext x
      simp [f,S,D,Identical,Subtype.forall]
    rw [h]
    exact (isOpen_discrete _).preimage hf
  have he : {x : Record V | Identical L M x → after L x = after M x} =
      {x : Record V | Identical L M x}ᶜ ∪ {x : Record V | after L x = after M x} := by
    ext x
    simp only [Set.mem_setOf_eq,Set.mem_union,Set.mem_compl_iff,imp_iff_not_or]
  rw [he]
  exact hu.isClosed_compl.union (isClosed_eq (after_continuous L) (after_continuous M))
end
end Transition.Table
#print axioms Transition.Table.list_identity
#print axioms Transition.Table.identity_closed