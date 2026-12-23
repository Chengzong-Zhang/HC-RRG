import Transition.SmallActivityPeel
namespace Transition.Part
open P8Hardcore Finset
noncomputable section
open Classical
set_option maxHeartbeats 800000
variable {n : ℕ}
variable (G : Graph n) (W : Finset (Fin n))

open SimpleGraph
def Close (r : ℕ) (i j : Fin n) : Prop := ∃ p : G.Walk i j, p.length ≤ r
def Agree (Z : Finset (Fin n)) (r : ℕ) (i : Fin n) :=
  ∀ j, Close G r i j → (j ∈ W ↔ j ∈ Z)

variable {G W} {Z : Finset (Fin n)} {i j x : Fin n} {r s t : ℕ}

theorem close_refl : Close G r i i := ⟨.nil,Nat.zero_le _⟩
theorem close_adj (h : G.Adj i j) : Close G 1 i j := ⟨.cons h .nil,le_rfl⟩
theorem Close.symm (h : Close G r i j) : Close G r j i := by
  obtain ⟨p,hp⟩ := h
  exact ⟨p.reverse,by rw [Walk.length_reverse]; exact hp⟩
theorem Close.mono (h : Close G r i j) (hle : r ≤ s) : Close G s i j := by
  obtain ⟨p,hp⟩ := h
  exact ⟨p,hp.trans hle⟩
theorem Close.trans (h : Close G r i j) (h' : Close G s j x) : Close G (r+s) i x := by
  obtain ⟨p,hp⟩ := h
  obtain ⟨q,hq⟩ := h'
  exact ⟨p.append q,by rw [Walk.length_append]; exact Nat.add_le_add hp hq⟩

theorem Agree.mono (h : Agree G W Z r i) (hle : s ≤ r) : Agree G W Z s i :=
  fun _ hh => h _ (hh.mono hle)
theorem Agree.shift (h : Agree G W Z r i) (hd : Close G s i j) (hle : s+t ≤ r) :
    Agree G W Z t j := fun _ hh => h _ ((hd.trans hh).mono hle)
theorem Agree.N_eq (h : Agree G W Z 1 i) : N G W i = N G Z i := by
  ext j
  by_cases ha : G.Adj i j
  · simp [N,ha,h j (close_adj ha)]
  simp [N,ha]
theorem Agree.peel_mem (h : Agree G W Z 1 i) : i ∈ peel G W ↔ i ∈ peel G Z := by
  simp only [peel,mem_filter,deg,h.N_eq,h i close_refl]
theorem Agree.low_mem (h : Agree G W Z 1 i) : i ∈ low G W ↔ i ∈ low G Z := by
  simp only [low,mem_filter,deg,h.N_eq,h i close_refl]
theorem Agree.peeled (h : Agree G W Z (r+1) i) :
    Agree G (peel G W) (peel G Z) r i :=
  fun _ hh => (h.shift hh le_rfl).peel_mem
theorem Agree.R_eq (h : Agree G W Z 2 i) : R G W i = R G Z i := by
  ext j
  rw [R_mem,R_mem]
  by_cases ha : G.Adj i j
  · rw [(h.mono (by decide : 1 ≤ 2)).low_mem,(h.shift (close_adj ha)
      (by decide : 1 + 1 ≤ 2)).low_mem]
  simp [ha]

theorem hop_close (h : j ∈ hop (R G W) i t) : Close G t i j := by
  induction t generalizing j with
  | zero =>
    rw [hop,mem_singleton] at h
    subst j
    exact close_refl
  | succ t ih =>
    rcases mem_union.mp h with hj|hj
    · exact (ih hj).mono (by omega)
    obtain ⟨x,hx,hj⟩ := mem_biUnion.mp hj
    exact (ih hx).trans (close_adj ((R_mem _ _ _ _).mp hj).2.2)

theorem Agree.hop_eq (h : Agree G W Z (t+1) i) : hop (R G W) i t = hop (R G Z) i t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [hop,hop,grow,grow,← ih (h.mono (by omega))]
    exact congrArg _ (biUnion_congr rfl fun x hx => (h.shift (hop_close hx) (by omega)).R_eq)
end
end Transition.Part
#print axioms Transition.Part.Agree.hop_eq
