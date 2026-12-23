import Transition.SmallActivityMarkCompare
import Transition.SmallActivityInherit
namespace Transition.RandomMark
open P8Hardcore Finset Real
noncomputable section
open Classical
set_option maxHeartbeats 950000
variable {n : ℕ} {θ : ℝ}
open Local Part Smooth
variable (G : Graph n) {d q r L s k : ℕ} {η ζ m : ℝ}

def W (r : ℕ) (M : Finset (Fin n)) := M.biUnion (ball G r)

theorem W_mem {M : Finset (Fin n)} {i : Fin n} :
    i ∈ W G r M ↔ ∃ j ∈ M, Close G r j i := by
  simp [W,ball]

theorem W_mono (h : r ≤ s) (M : Finset (Fin n)) : W G r M ⊆ W G s M := by
  intro i hi
  obtain ⟨j,hj,hh⟩ := (W_mem G).mp hi
  exact (W_mem G).mpr ⟨j,hj,hh.mono h⟩

theorem W_hit (M : Finset (Fin n)) (r : ℕ) (i : Fin n) :
    i ∈ W G r M ↔ ¬ Disjoint M (ball G r i) := by
  rw [W_mem,not_disjoint_iff]
  exact ⟨fun ⟨j,hj,h⟩ => ⟨j,hj,mem_filter.mpr ⟨mem_univ _,h.symm⟩⟩,
    fun ⟨j,hj,h⟩ => ⟨j,hj,(mem_filter.mp h).2.symm⟩⟩

theorem W_card (hd : DegreeLE G d) (r : ℕ) (M : Finset (Fin n)) :
    ((W G r M).card:ℝ) ≤ ((d:ℝ)+1)^r * M.card := by
  have hc : (W G r M).card ≤ (d+1)^r*M.card := by
    refine card_biUnion_le.trans ((sum_le_sum fun i _ => Spread.ball_card G hd i r).trans_eq ?_)
    rw [sum_const,smul_eq_mul,mul_comm]
  exact_mod_cast hc

theorem rim_subset (M B : Finset (Fin n)) (hs : B ⊆ W G r M) (hk : L+1 ≤ k) :
    rim G B L ⊆ (W G (r+k) M \ W G (r-k) M) ∪ W G k (W G r M \ B) ∪
      (if r < k then W G (r+k) M else ∅) := by
  intro i hi
  obtain ⟨j,hj,x,hx,h⟩ := (mem_filter.mp hi).2
  have ha := (mem_filter.mp hx).2
  have hj' : j ∉ B := mem_compl.mp (mem_filter.mp hj).1
  have h1 : Close G k i j := h.elim (fun hh => hh.mono (by omega)) (fun hh =>
    (hh.trans (close_adj ha.symm)).mono hk)
  have h2 : Close G k i x := h.elim (fun hh => (hh.trans (close_adj ha)).mono hk)
    (fun hh => hh.mono (by omega))
  have hout : i ∈ W G (r+k) M := by
    obtain ⟨z,hz,hz'⟩ := (W_mem G).mp (hs (mem_filter.mp hx).1)
    exact (W_mem G).mpr ⟨z,hz,hz'.trans h2.symm⟩
  by_cases hkr : r < k
  · rw [if_pos hkr]
    exact mem_union_right _ hout
  refine mem_union_left _ ?_
  by_cases hw : j ∈ W G r M
  · exact mem_union_right _ ((W_mem G).mpr ⟨j,mem_sdiff.mpr ⟨hw,hj'⟩,h1.symm⟩)
  refine mem_union_left _ (mem_sdiff.mpr ⟨hout,fun hn => ?_⟩)
  obtain ⟨z,hz,hh⟩ := (W_mem G).mp hn
  exact hw ((W_mem G).mpr ⟨z,hz,(hh.trans h1).mono (by omega)⟩)

def endpoints (A : Finset (Fin n)) (l : Fin n → Fin n) :=
  A.filter (fun i => ∃ j ∈ Part.N G A i, l i ≠ l j)

theorem endpoints_card (A : Finset (Fin n)) (l : Fin n → Fin n) :
    ((endpoints G A l).card:ℝ) ≤ Part.cut G A l := by
  unfold endpoints Part.cut
  rw [← sum_boole]
  refine sum_le_sum fun i _ => ?_
  have hn j (_ : j ∈ Part.N G A i) : 0 ≤ if l i ≠ l j then (1:ℝ) else 0 := by split <;> norm_num
  split
  · rename_i he
    obtain ⟨j,hj,h⟩ := he
    exact le_trans (by rw [if_pos h]) (single_le_sum hn hj)
  exact sum_nonneg hn

theorem labels_reach {A B : Finset (Fin n)} {l : Fin n → Fin n}
    (hs : B ⊆ A) (hb : ∀ i ∈ B, i ∉ endpoints G A l)
    {i j : ↥B} (h : (Green.blockGraph G B).Reachable i j) : l i.val = l j.val := by
  obtain ⟨p⟩ := h
  induction p with
  | nil => rfl
  | @cons x y z h p ih =>
    exact Eq.trans (Classical.byContradiction fun hn => hb x.val x.property
      (mem_filter.mpr ⟨hs x.property,y.val,mem_filter.mpr ⟨hs y.property,h⟩,hn⟩)) ih

theorem selected_layer (hq : 0 < q) {O : Oracle q n} (ho : Valid G O r η ζ)
    (hg : Amp.Balls G r) (hs : Amp.SparseTo G η m) (A : Finset (Fin n)) (ha : (A.card:ℝ) ≤ m) :
    ∃ B ⊆ A, pseudo G B ∧ ((A \ B).card:ℝ) ≤ 2*ζ*A.card := by
  have hw : sparse G A η := fun U hu => hs U ((Nat.cast_le.mpr (card_le_card hu)).trans ha)
  have he : ∃ s, Part.cut G A (O s A) ≤ 2*ζ*A.card := by
    by_contra! hn
    have h : (∑ _s : Seed q n, 2*ζ*A.card) < ∑ s, Part.cut G A (O s A) :=
      sum_lt_sum_of_nonempty (show (univ : Finset (Seed q n)).Nonempty from
        ⟨(⟨0,hq⟩,Equiv.refl _),mem_univ _⟩) (fun s _ => hn s)
    rw [sum_const,card_univ,nsmul_eq_mul,mul_comm] at h
    exact not_le_of_gt h (ho.2.2 A hw)
  obtain ⟨s,hs⟩ := he
  let B := A \ endpoints G A (O s A)
  refine ⟨B,sdiff_subset,?_,?_⟩
  · intro x
    let H := Green.blockGraph G B
    let V := {y // H.Reachable x y}
    have hmem (y : V) : y.val.val ∈ ball G r x.val := by
      have hl := labels_reach G (l:=O s A) (sdiff_subset : B ⊆ A)
        (fun _ hi => (mem_sdiff.mp hi).2) y.property
      exact mem_filter.mpr ⟨mem_univ _,ho.1 s A _ _ (mem_sdiff.mp x.property).1
        (mem_sdiff.mp y.val.property).1 hl⟩
    let e : V → ↥(ball G r x.val) := fun y => ⟨y.val.val,hmem y⟩
    have hi : Function.Injective e := fun y z h => Subtype.ext (Subtype.ext
      (congrArg (fun w : ↥(ball G r x.val) => w.val) h))
    exact cycle_comap _ e hi (hg x.val)
  have hsub : A \ B ⊆ endpoints G A (O s A) := by
    intro i hi
    exact Classical.byContradiction fun hh => (mem_sdiff.mp hi).2
      (mem_sdiff.mpr ⟨(mem_sdiff.mp hi).1,hh⟩)
  exact (Nat.cast_le.mpr (card_le_card hsub)).trans ((endpoints_card G A _).trans hs)
end
end Transition.RandomMark
#print axioms Transition.RandomMark.selected_layer
#print axioms Transition.RandomMark.rim_subset