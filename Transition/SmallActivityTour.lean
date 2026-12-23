import Transition.SmallActivityProduct
namespace Transition.Local
open P8Hardcore Finset SimpleGraph
noncomputable section
open Classical
set_option maxHeartbeats 700000
variable {n d : ℕ} (G : Graph n)

def traced (i : Fin n) : ℕ → Finset (Finset (Fin n))
  | 0 => {{i}}
  | t+1 => (univ.filter (G.Adj i)).biUnion fun j => (traced j t).image (insert i)

theorem trace_count (hd : DegreeLE G d) (i : Fin n) (t : ℕ) :
    (traced G i t).card ≤ d^t := by
  induction t generalizing i with
  | zero => simp [traced]
  | succ t ih =>
    have h : ((univ.filter (G.Adj i) : Finset (Fin n)) : Set (Fin n)) = G.neighborSet i := by
      ext; simp
    have hh := hd i
    rw [← h,Set.ncard_coe_Finset] at hh
    rw [traced,pow_succ']
    refine card_biUnion_le.trans ?_
    refine (sum_le_sum (s:=univ.filter (G.Adj i)) (g:=fun _ => d^t)
      (fun j _ => card_image_le.trans (ih j))).trans ?_
    rw [sum_const,smul_eq_mul]
    exact Nat.mul_le_mul_right _ hh

theorem trace_walk {i j : Fin n} (p : G.Walk i j) :
    p.support.toFinset ∈ traced G i p.length := by
  induction p with
  | nil => simp [traced]
  | @cons i j k hij p ih =>
    rw [Walk.length_cons,traced,Walk.support_cons,List.toFinset_cons]
    exact mem_biUnion.mpr ⟨j,mem_filter.mpr ⟨mem_univ _,hij⟩,mem_image_of_mem _ ih⟩

def Tour (i : Fin n) (A : Finset (Fin n)) : Prop :=
  ∃ p : G.Walk i i, p.support.toFinset = A ∧ p.length = 2*(A.card-1)

theorem tour_add {i j k : Fin n} {A : Finset (Fin n)}
    (h : Tour G i A) (hj : j ∈ A) (hk : k ∉ A) (he : G.Adj j k) :
    Tour G i (insert k A) := by
  obtain ⟨p,hp,hl⟩ := h
  have hm : j ∈ p.support := List.mem_toFinset.mp (hp.symm ▸ hj)
  let a := p.takeUntil j hm
  let b := p.dropUntil j hm
  have hh : a.append b = p := p.take_spec hm
  refine ⟨a.append (Walk.cons he (Walk.cons he.symm b)),?_,?_⟩
  · ext z
    have hs : z ∈ A ↔ z ∈ a.support ∨ z ∈ b.support := by
      rw [← Walk.mem_support_append_iff,hh,← hp,List.mem_toFinset]
    have hj' : z = j → z ∈ b.support := fun h => h.symm ▸ b.start_mem_support
    simp only [List.mem_toFinset,Walk.mem_support_append_iff,Walk.support_cons,List.mem_cons,
      mem_insert,hs]
    tauto
  · have hs := congrArg Walk.length hh
    rw [Walk.length_append] at hs
    have ha := card_pos.mpr (show A.Nonempty from ⟨j,hj⟩)
    rw [Walk.length_append,Walk.length_cons,Walk.length_cons,card_insert_of_not_mem hk]
    omega

def Whole (B : Finset (Fin n)) : Prop :=
  ∀ A C, Separated G A C → A ∪ C = B → A.Nonempty → C.Nonempty → False

theorem whole_tour {B : Finset (Fin n)} (h : Whole G B) {i} (hi : i ∈ B) :
    Tour G i B := by
  let T := B.powerset.filter (Tour G i)
  have ht : T.Nonempty := by
    refine ⟨{i},mem_filter.mpr ⟨mem_powerset.mpr (singleton_subset_iff.mpr hi),Walk.nil,?_⟩⟩
    simp
  obtain ⟨A,hA,hmax⟩ := exists_max_image T card ht
  obtain ⟨hab,ha⟩ := mem_filter.mp hA
  have hs := mem_powerset.mp hab
  have hn : A.Nonempty := by
    obtain ⟨p,hp,_⟩ := ha
    exact ⟨i,hp ▸ List.mem_toFinset.mpr p.start_mem_support⟩
  by_cases e : A = B
  · exact e ▸ ha
  have hc : (B \ A).Nonempty := by
    by_contra! h0
    exact e (Subset.antisymm hs (sdiff_eq_empty_iff_subset.mp (not_nonempty_iff_eq_empty.mp h0)))
  apply False.elim
  apply h A (B \ A) _ (union_sdiff_of_subset hs) hn hc
  refine ⟨disjoint_left.mpr (fun _ h h' => (mem_sdiff.mp h').2 h),?_⟩
  intro j hj k hk hadj
  have hm := mem_sdiff.mp hk
  have hh := hmax (insert k A) (mem_filter.mpr
    ⟨mem_powerset.mpr (insert_subset hm.1 hs),tour_add G ha hj hm.2 hadj⟩)
  rw [card_insert_of_not_mem hm.2] at hh
  omega

end
end Transition.Local
#print axioms Transition.Local.whole_tour
