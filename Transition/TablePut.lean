import Transition.TableClear
namespace Transition.Table
noncomputable section
open Classical P8Hardcore Finset Filter MeasureTheory BranchHeap Band
open scoped Topology ENNReal
set_option maxHeartbeats 1200000
variable {V : Type} {d : ℕ} {N : V → Fin d → V} {o : V} {T : SimpleGraph V}
  {ν μ : Measure (Record V)} {C B : ℝ} {y : ℕ → ℝ} {l : ℝ} {D : Set V}

variable {x z w : Record V} {i : V} {L M : List V} {J A S : Finset V}

def put (J A : Finset V) (x : Record V) := after A.toList (clear J x)

theorem put_moves (h : A ⊆ J) (x : Record V) : Moves (↑J) x (put J A x) :=
  (clear_moves J x).trans ⟨A.toList,fun j hj => h (mem_toList.mp hj),rfl⟩

theorem put_measurable [Countable V] (J A : Finset V) : Measurable (put J A) :=
  (after_continuous _).measurable.comp (clear_measurable _)

theorem Perfect.put_bits (hx : Perfect N x) (h : Prescribed N J A x) (hi : i ∈ J) :
    (put J A x).1 i [] = true ↔ i ∈ A :=
  (hx.fill h A.toList (fun _ => mem_toList.mp) (nodup_toList _) i hi).trans mem_toList

theorem Perfect.put_own (hx : Perfect N x) (hN : TreePorts T N)
    (hS : S ⊆ J) (hA : ∀ i, i ∈ A ↔ i ∈ S ∧ x.1 i [] = true) :
    ∀ i ∈ S, (put J A x).1 i [] = x.1 i [] := by
  have ha : Prescribed N J A x := by
    refine ⟨fun j hj => hS ((hA j).mp hj).1,fun j hj k => ?_⟩
    have h₀ := hx.noConflict ((hA j).mp hj).2 k (hN.adj j k).ne
    exact ⟨fun h => Bool.false_ne_true (h₀.symm.trans ((hA _).mp h).2),fun _ => h₀⟩
  intro j hj
  exact Bool.eq_iff_iff.mpr ((hx.put_bits ha (hS hj)).trans
    ((hA j).trans (and_iff_right hj)))

def Buffer (N : V → Fin d → V) (D : Set V) (S J : Finset V) :=
  S ⊆ J ∧ (↑J : Set V) ⊆ D ∧ ∀ i ∈ S, ∀ j, N i j ∈ D → N i j ∈ J

theorem buffer_exists (N : V → Fin d → V) (h : (↑S : Set V) ⊆ D) :
    ∃ J, Buffer N D S J := by
  let J := S ∪ ((S.biUnion fun i => univ.image (N i)).filter (· ∈ D))
  refine ⟨J,subset_union_left,fun i hi => ?_,fun i hi j hj => ?_⟩
  · exact (mem_union.mp hi).elim (fun hs => h hs) (fun hs => (mem_filter.mp hs).2)
  exact mem_union.mpr (Or.inr (mem_filter.mpr
    ⟨mem_biUnion.mpr ⟨i,hi,mem_image.mpr ⟨j,mem_univ _,rfl⟩⟩,hj⟩))

theorem Perfect.put_fixed (hx : Perfect N x) (h : Buffer N D S J) (ha : A ⊆ S)
    (hi : i ∈ D) : ∀ k ∈ S, (put J A (shift i x)).1 k [] = (put J A x).1 k [] := by
  let K := (↑J : Set V) ∪ Dᶜ
  have h₁ : ∀ k ∈ K, (clear J (shift i x)).1 k [] = (clear J x).1 k [] := by
    intro k hk
    by_cases h' : k ∈ J
    · exact ((hx.step i).cleared h').trans (hx.cleared h').symm
    have hki : i ≠ k := by
      rintro rfl
      exact (hk.resolve_left h') hi
    exact (((hx.step i).fixed (clear_moves J _) h').trans (hx.valid.fixed [] i k hki)).trans
      (hx.fixed (clear_moves J _) h').symm
  have h₂ : ∀ L : List V, (∀ j ∈ L, j ∈ S) →
      ∀ k ∈ K, (after L (clear J (shift i x))).1 k [] = (after L (clear J x)).1 k [] := by
    intro L
    induction L using List.reverseRecOn with
    | nil => exact fun _ => h₁
    | append_singleton L u ih =>
      intro hl k hk
      have hu := hl u (by simp)
      have hz := ih (fun j hj => hl j (by simp [hj]))
      let z := after L (clear J (shift i x))
      let w := after L (clear J x)
      have hZ : Perfect N z := (hx.step i).moves
        ((clear_moves J _).trans ⟨L,fun j hj => h.1 (hl j (by simp [hj])),rfl⟩)
      have hW : Perfect N w := hx.moves
        ((clear_moves J _).trans ⟨L,fun j hj => h.1 (hl j (by simp [hj])),rfl⟩)
      rw [← after_append,← after_append]
      change (shift u z).1 k [] = (shift u w).1 k []
      by_cases e : u = k
      · subst k
        rw [Bool.eq_iff_iff,hZ.flips,hW.flips]
        exact and_congr (iff_of_eq (congrArg (· = false) (hz u hk))) (forall_congr' fun j =>
          iff_of_eq (congrArg (· = false) (hz (N u j) (by
            by_cases hj : N u j ∈ D
            · exact Or.inl (h.2.2 u hu j hj)
            exact Or.inr hj))))
      exact ((hZ.valid.fixed [] u k e).trans (hz k hk)).trans (hW.valid.fixed [] u k e).symm
  exact fun k hk => h₂ A.toList (fun _ hj => ha (mem_toList.mp hj)) k (Or.inl (h.1 hk))

end
end Transition.Table

#print axioms Transition.Table.Perfect.put_fixed
