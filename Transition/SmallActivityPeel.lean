import Transition.SmallActivityHop
import Transition.SmallActivityWin
namespace Transition.Part
open P8Hardcore Finset
noncomputable section
open Classical
set_option maxHeartbeats 800000
variable {n : ℕ}

variable (G : Graph n) (W : Finset (Fin n))

def N (i : Fin n) := W.filter (G.Adj i)
def deg (i : Fin n) := (N G W i).card
def peel := W.filter fun i => 1 < deg G W i
def low := W.filter fun i => deg G W i ≤ 2
def high := W.filter fun i => 2 < deg G W i
def thin := W.filter fun i => deg G W i ≤ 1
def R (i : Fin n) := if i ∈ low G W then N G (low G W) i else ∅

theorem R_mem (i j : Fin n) : j ∈ R G W i ↔ i ∈ low G W ∧ j ∈ low G W ∧ G.Adj i j := by
  by_cases hi : i ∈ low G W <;> simp [R,N,hi]

theorem R_symm (i j : Fin n) : i ∈ R G W j → j ∈ R G W i := by
  rw [R_mem,R_mem]
  exact fun ⟨h1,h2,h3⟩ => ⟨h2,h1,h3.symm⟩

theorem R_deg (i : Fin n) : (R G W i).card ≤ 2 := by
  rw [R]
  split
  next hi =>
    refine (card_le_card ?_).trans (mem_filter.mp hi).2
    exact filter_subset_filter _ (filter_subset _ _)
  simp

theorem deg_bound {d : ℕ} (hd : Local.DegreeLE G d) (i : Fin n) : deg G W i ≤ d := by
  have hsub : (N G W i : Set (Fin n)) ⊆ G.neighborSet i := fun _ h => (mem_filter.mp h).2
  simpa [deg] using (Set.ncard_le_ncard hsub).trans (hd i)

def base (k : ℕ) (π : Rank n) (i : Fin n) := first π i (hop (R G W) i k)

def labels (k : ℕ) (π : Rank n) : ℕ → Finset (Fin n) → Fin n → Fin n
  | 0, A, i => base G A k π i
  | t+1, A, i =>
    if i ∈ peel G A then labels k π t (peel G A) i
    else if h : (N G A i).Nonempty then
      if h.choose ∈ peel G A then labels k π t (peel G A) h.choose else min i h.choose
    else i

theorem removed {i j : Fin n} (hi : i ∈ W) (hj : j ∈ W) (ha : G.Adj i j)
    (hp : i ∉ peel G W) (k : ℕ) (π : Rank n) (t : ℕ) :
    labels G k π (t+1) W i =
      if j ∈ peel G W then labels G k π t (peel G W) j else min i j := by
  have hj' : j ∈ N G W i := mem_filter.mpr ⟨hj,ha⟩
  have hn : (N G W i).Nonempty := ⟨j,hj'⟩
  have hle : (N G W i).card ≤ 1 := le_of_not_gt (fun h => hp (mem_filter.mpr ⟨hi,h⟩))
  have he := card_le_one.mp hle _ hn.choose_spec _ hj'
  rw [labels,if_neg hp,dif_pos hn,he]

theorem restored {i j : Fin n} (hi : i ∈ W) (hj : j ∈ W) (ha : G.Adj i j)
    (hp : i ∉ peel G W) (k : ℕ) (π : Rank n) (t : ℕ) :
    labels G k π (t+1) W i = labels G k π (t+1) W j := by
  rw [removed G W hi hj ha hp]
  by_cases hj' : j ∈ peel G W
  · rw [if_pos hj',labels,if_pos hj']
  rw [if_neg hj',removed G W hj hi ha.symm hj',if_neg hp,min_comm]

def cut (L : Fin n → Fin n) := ∑ i ∈ W, ∑ j ∈ N G W i, if L i ≠ L j then (1:ℝ) else 0

theorem cut_peel (k : ℕ) (π : Rank n) (t : ℕ) :
    cut G W (labels G k π (t+1) W) = cut G (peel G W) (labels G k π t (peel G W)) := by
  unfold cut
  have hsub : peel G W ⊆ W := filter_subset _ _
  rw [← sum_subset hsub (f:= fun i => ∑ j ∈ N G W i,
    if labels G k π (t+1) W i ≠ labels G k π (t+1) W j then (1:ℝ) else 0)]
  · refine sum_congr rfl fun i hi => ?_
    have hne : N G (peel G W) i ⊆ N G W i := filter_subset_filter _ hsub
    rw [← sum_subset hne]
    · refine sum_congr rfl fun j hj => ?_
      simp only [labels,if_pos hi,if_pos (mem_filter.mp hj).1]
    intro j hj hn
    obtain ⟨hj',ha⟩ := mem_filter.mp hj
    have hp : j ∉ peel G W := fun h => hn (mem_filter.mpr ⟨h,ha⟩)
    simp [restored G W hj' (hsub hi) ha.symm hp]
  intro i hi hn
  refine sum_eq_zero fun j hj => ?_
  obtain ⟨hj',ha⟩ := mem_filter.mp hj
  simp [restored G W hi hj' ha hn]
end
end Transition.Part
#print axioms Transition.Part.cut_peel
