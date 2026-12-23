import Transition.SmallActivityLocalLSI
namespace Transition.Part
open P8Hardcore Finset
noncomputable section
open Classical
set_option maxHeartbeats 700000
variable {n : ℕ}
abbrev Rank (n : ℕ) := Equiv.Perm (Fin n)

def first (π : Rank n) (a : Fin n) (S : Finset (Fin n)) :=
  if h : S.Nonempty then (exists_min_image S π h).choose else a

theorem first_min (π : Rank n) (a : Fin n) {S : Finset (Fin n)} (hs : S.Nonempty) :
    first π a S ∈ S ∧ ∀ i ∈ S, π (first π a S) ≤ π i := by
  rw [first,dif_pos hs]
  exact (exists_min_image S π hs).choose_spec

theorem first_eq (π : Rank n) (a : Fin n) {S : Finset (Fin n)} (i : Fin n)
    (hi : i ∈ S) (h : ∀ j ∈ S, π i ≤ π j) : first π a S = i := by
  have hm := first_min π a ⟨i,hi⟩
  exact π.injective (le_antisymm (hm.2 i hi) (h _ hm.1))

theorem first_restrict (π : Rank n) (a b : Fin n) {S T : Finset (Fin n)}
    (hs : S.Nonempty) (ht : T ⊆ S) (h : first π a S ∈ T) :
    first π b T = first π a S :=
  first_eq π b _ h (fun i hi => (first_min π a hs).2 i (ht hi))

def wins (a i : Fin n) (S : Finset (Fin n)) :=
  ∑ π : Rank n, if first π a S = i then (1:ℝ) else 0

theorem win_equal (a : Fin n) {S : Finset (Fin n)} {i j : Fin n}
    (hi : i ∈ S) (hj : j ∈ S) : wins a i S = wins a j S := by
  let e := Equiv.swap i j
  have hm {k} (hk : k ∈ S) : e k ∈ S := by
    by_cases h : k = i
    · simpa [e,h] using hj
    by_cases h' : k = j
    · simpa [e,h'] using hi
    simpa [e,Equiv.swap_apply_of_ne_of_ne h h'] using hk
  have hmin (π : Rank n) (x y) (he : e y = x) (hy : y ∈ S) (h : first π a S = x) :
      first (π*e) a S = y := by
    apply first_eq _ _ _ hy
    intro k hk
    change π (e y) ≤ π (e k)
    rw [he,← h]
    exact (first_min π a ⟨i,hi⟩).2 _ (hm hk)
  unfold wins
  apply Fintype.sum_equiv (Equiv.mulRight e)
  intro π
  have he : first π a S = i ↔ first (π*e) a S = j := by
    refine ⟨hmin π i j (by simp [e]) hj,fun h => ?_⟩
    have hh := hmin (π*e) j i (by simp [e]) hi h
    simpa [mul_assoc,e] using hh
  change (if first π a S = i then (1:ℝ) else 0) = if first (π*e) a S = j then 1 else 0
  simp only [he]

theorem win_total (a : Fin n) {S : Finset (Fin n)} (hs : S.Nonempty) :
    (∑ i ∈ S, wins a i S) = (Fintype.card (Rank n):ℝ) := by
  unfold wins
  rw [sum_comm]
  simp [sum_ite_eq, (first_min _ a hs).1]

theorem win_uniform (a : Fin n) {S : Finset (Fin n)} {i : Fin n}
    (hi : i ∈ S) : (S.card:ℝ)*wins a i S = Fintype.card (Rank n) := by
  rw [← win_total a (show S.Nonempty from ⟨i,hi⟩),← nsmul_eq_mul,← sum_const]
  exact sum_congr rfl fun _ hj => win_equal a hi hj

theorem win_subset (a : Fin n) {S T : Finset (Fin n)} (ht : T ⊆ S) :
    (S.card:ℝ) * (∑ π : Rank n, if first π a S ∈ T then (1:ℝ) else 0) =
      T.card * (Fintype.card (Rank n):ℝ) := by
  have hh : (∑ π : Rank n, if first π a S ∈ T then (1:ℝ) else 0) = ∑ i ∈ T, wins a i S := by
    unfold wins
    rw [sum_comm (s:=T)]
    exact sum_congr rfl fun _ _ => by rw [sum_ite_eq]
  rw [hh,mul_sum,← nsmul_eq_mul,← sum_const]
  exact sum_congr rfl fun i hi => win_uniform a (ht hi)

end
end Transition.Part
#print axioms Transition.Part.win_subset
