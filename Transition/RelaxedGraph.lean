import P8Hardcore.Bochner

namespace Transition.Relaxed
open P8Hardcore Finset
noncomputable section
open Classical
variable {V : Type*} (G : SimpleGraph V)

/-- Remove exactly the edges disjoint from S. -/
def graph (S : State G) : SimpleGraph V where
  Adj i j := G.Adj i j ∧ (i ∈ S.val ∨ j ∈ S.val)
  symm := fun _ _ h => ⟨h.1.symm,h.2.symm⟩
  loopless := fun _ h => h.1.ne rfl

def embed (S X : State G) : State (graph G S) :=
  ⟨X.val,(SimpleGraph.isIndepSet_iff _).mpr
    (fun _ hx _ hy hxy had => (SimpleGraph.isIndepSet_iff _).mp X.property hx hy hxy had.1)⟩

def neighbor (S : State G) (i : V) := ∃ j ∈ S.val, G.Adj i j

/-- With wide=false, coordinates off the anchor and its neighborhood are ignored. -/
def reverseAt (S : State G) (wide : Bool) (i : V) :=
  i ∉ S.val ∧ (wide = true ∨ neighbor G S i)

def above (S : State G) (wide : Bool) (X Y : Finset V) : Prop :=
  (∀ i ∈ S.val, i ∈ Y → i ∈ X) ∧ (∀ i, reverseAt G S wide i → i ∈ X → i ∈ Y)

theorem start (S X : State G) (wide : Bool) (hs : S.val ⊆ X.val)
    (hw : wide = true → X = S) (Y : State (graph G S)) : above G S wide X.val Y.val := by
  refine ⟨fun _ hi _ => hs hi,fun i hi hx => ?_⟩
  rcases hi.2 with h|⟨j,hj,ha⟩
  · rw [hw h] at hx
    exact (hi.1 hx).elim
  · exact ((SimpleGraph.isIndepSet_iff G).mp X.property hx (hs hj) ha.ne ha).elim

def put (X : State G) (i : V) (c : Bool) : State G :=
  let E := eraseState G X i
  if c then if h : Available G E i then insertState G E i h else E else E

theorem put_here (X : State G) (i : V) (c : Bool) :
    i ∈ (put G X i c).val ↔ c = true ∧ ∀ j ∈ X.val, ¬ G.Adj i j := by
  let E := eraseState G X i
  have hn : i ∉ E.val := Finset.not_mem_erase _ _
  have he : Available G E i ↔ ∀ j ∈ X.val, ¬ G.Adj i j := by
    rw [available_iff_neighbors, and_iff_right hn]
    exact ⟨fun h j hj ha => h _ (mem_erase.mpr ⟨ha.ne.symm,hj⟩) ha,
      fun h j hj => h j (mem_of_mem_erase hj)⟩
  change i ∈ (if c then if h : Available G E i then insertState G E i h else E else E).val ↔ _
  rw [← he]
  by_cases h : Available G E i <;> cases c <;> simp [h,hn,insertState]

theorem put_away (X : State G) (i : V) (c : Bool) {j : V} (hj : j ≠ i) :
    j ∈ (put G X i c).val ↔ j ∈ X.val := by
  unfold put
  dsimp only
  split_ifs <;> simp [insertState,eraseState,hj]

theorem preserved (S : State G) (wide : Bool) (X : State G) (Y : State (graph G S))
    (ho : above G S wide X.val Y.val) (i : V) (c : Bool) :
    above G S wide (put G X i c).val (put (graph G S) Y i c).val := by
  constructor
  · intro j hj hy
    by_cases he : j = i
    · subst j
      rw [put_here] at hy ⊢
      refine ⟨hy.1, fun a ha had => ?_⟩
      have hr : reverseAt G S wide a :=
        ⟨fun h => (SimpleGraph.isIndepSet_iff _).mp S.property hj h had.ne had,
          Or.inr ⟨i,hj,had.symm⟩⟩
      exact hy.2 a (ho.2 a hr ha) ⟨had,Or.inl hj⟩
    · exact (put_away G X i c he).mpr (ho.1 _ hj ((put_away _ Y i c he).mp hy))
  · intro j hj hx
    by_cases he : j = i
    · subst j
      rw [put_here] at hx ⊢
      exact ⟨hx.1,fun a ha had => hx.2 a (ho.1 a (had.2.resolve_left hj.1) ha) had.1⟩
    · exact (put_away _ Y i c he).mpr (ho.2 _ hj ((put_away _ X i c he).mp hx))

end
end Transition.Relaxed
