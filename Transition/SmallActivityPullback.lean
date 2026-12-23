import Transition.SmallActivitySquares
namespace Transition.Local
open P8Hardcore Finset SimpleGraph
open scoped Sym2
noncomputable section
open Classical
set_option maxHeartbeats 700000
variable {V : Type} (G : SimpleGraph V) (v w : V)

abbrev puncture := G.deleteEdges {s(v,w)}

def into (X : State G) : State (puncture G v w) :=
  ⟨X.val,(isIndepSet_iff _).mpr (fun _ hx _ hy hxy h =>
    (isIndepSet_iff _).mp X.property hx hy hxy (deleteEdges_adj.mp h).1)⟩

theorem away {i j : V} (hi : i ≠ v) (hj : j ≠ v) :
    (puncture G v w).Adj i j ↔ G.Adj i j := by
  simp [puncture,deleteEdges_adj,Sym2.eq_iff,hi,hj]

def strip (Y : State (puncture G v w)) : State G := by
  refine ⟨Y.val.erase v,(isIndepSet_iff _).mpr ?_⟩
  intro i hi j hj hij h
  exact (isIndepSet_iff _).mp Y.property (Finset.mem_of_mem_erase hi)
    (Finset.mem_of_mem_erase hj) hij ((away G v w (ne_of_mem_erase hi) (ne_of_mem_erase hj)).mpr h)

theorem strip_mem {Y : State (puncture G v w)} {i : V} :
    i ∈ (strip G v w Y).val ↔ i ≠ v ∧ i ∈ Y.val := mem_erase

theorem strip_into {X : State G} (h : v ∉ X.val) : strip G v w (into G v w X) = X :=
  Subtype.ext (erase_eq_of_not_mem h)

theorem into_strip {Y : State (puncture G v w)} (h : v ∉ Y.val) : into G v w (strip G v w Y) = Y :=
  Subtype.ext (erase_eq_of_not_mem h)

theorem strip_available {Y : State (puncture G v w)} {i : V} (hi : i ≠ v)
    (h : Available (puncture G v w) Y i) : Available G (strip G v w Y) i := by
  rw [available_iff_neighbors] at h ⊢
  exact ⟨fun x => h.1 (mem_of_mem_erase x),fun j hj hj' => h.2 j
    (mem_of_mem_erase hj) ((away G v w hi (ne_of_mem_erase hj)).mpr hj')⟩

theorem strip_insert {Y : State (puncture G v w)} {i : V} (hi : i ≠ v)
    (h : Available (puncture G v w) Y i) :
    strip G v w (insertState _ Y i h) = insertState G (strip G v w Y) i (strip_available G v w hi h) := by
  apply Subtype.ext
  ext j
  simp [strip_mem,insertState]
  grind

theorem strip_vertex {Y : State (puncture G v w)} (h : Available (puncture G v w) Y v) :
    strip G v w (insertState _ Y v h) = strip G v w Y := by
  apply Subtype.ext
  ext j
  simp [strip_mem,insertState]
  grind

theorem into_available {X : State G} {i : V} (h : Available G X i) :
    Available (puncture G v w) (into G v w X) i := by
  rw [available_iff_neighbors] at h ⊢
  exact ⟨h.1,fun j hj e => h.2 j hj (deleteEdges_adj.mp e).1⟩

def pull (g : Field G) : Field (puncture G v w) :=
  fun i Y => if i ≠ v ∧ Available (puncture G v w) Y i then g i (strip G v w Y) else 0

theorem pull_legal (g : Field G) : Legal (puncture G v w) (pull G v w g) := by
  intro i Y h
  simp [pull,h]

theorem pull_gradient (g : Field G) (Y : State (puncture G v w)) (i j : V)
    (ha : i ≠ j) (hn : ¬(puncture G v w).Adj i j)
    (hi : Available (puncture G v w) Y i) (hj : Available (puncture G v w) Y j) :
    birthGradient (puncture G v w) (pull G v w g i) j Y =
      if i ≠ v ∧ j ≠ v then birthGradient G (g i) j (strip G v w Y) else 0 := by
  have hh := (available_insert_iff _ Y j i hj).mpr ⟨ha,hn,hi⟩
  rw [birthGradient,dif_pos hj]
  by_cases hiv : i = v
  · simp [pull,hiv]
  rw [pull,pull,if_pos ⟨hiv,hh⟩,if_pos ⟨hiv,hi⟩]
  by_cases hjv : j = v
  · subst j
    rw [strip_vertex G v w hj]
    simp
  rw [if_pos ⟨hiv,hjv⟩,birthGradient,dif_pos (strip_available G v w hjv hj),strip_insert G v w hjv hj]

theorem pull_square (u : V → ℝ) (hu : ∀ i, 0 < u i) (g : Field G)
    (Y : State (puncture G v w)) (i j : V) :
    squareAt (puncture G v w) u (pull G v w g) Y i j ≤ squareAt G u g (strip G v w Y) i j := by
  by_cases h : i ≠ j ∧ ¬(puncture G v w).Adj i j ∧
      Available (puncture G v w) Y i ∧ Available (puncture G v w) Y j
  · obtain ⟨ha,hn,hi,hj⟩ := h
    have hn' : ¬ (puncture G v w).Adj j i := fun h => hn h.symm
    rw [squareAt,skew,if_pos ⟨ha,hn⟩,
      pull_gradient G v w g Y i j ha hn hi hj,
      pull_gradient G v w g Y j i ha.symm hn' hj hi]
    by_cases hv : i ≠ v ∧ j ≠ v
    · have hh := mt (away G v w hv.1 hv.2).mpr hn
      rw [if_pos hv,if_pos ⟨hv.2,hv.1⟩,squareAt,skew,if_pos ⟨ha,hh⟩]
    rw [if_neg hv,if_neg (show ¬(j ≠ v ∧ i ≠ v) from fun hh => hv ⟨hh.2,hh.1⟩)]
    simpa using square_nonneg G u hu g (strip G v w Y) i j
  rw [squareAt,skew_zero _ (pull_legal G v w g) Y i j h]
  simpa using square_nonneg G u hu g (strip G v w Y) i j

end
end Transition.Local
