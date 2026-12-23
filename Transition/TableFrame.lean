import Transition.TableReveal
import Transition.SmallActivityBridgeProjected
namespace Transition.Table
noncomputable section
open Classical P8Hardcore Finset Filter MeasureTheory BranchHeap Band
open scoped Topology ENNReal
set_option maxHeartbeats 1200000
variable {V : Type} {d : ℕ} {N : V → Fin d → V} {o : V} {T : SimpleGraph V}
  {ν μ : Measure (Record V)} {C B : ℝ} {y : ℕ → ℝ} {l : ℝ} {D : Set V}

variable {x z w : Record V} {i : V} {L M : List V} {J A S : Finset V}



def active (N : V → Fin d → V) (J : Finset V) (x : Record V) :=
  J.filter fun i => ∀ k, N i k ∉ J → x.1 (N i k) [] = false

def frame (N : V → Fin d → V) (J A : Finset V) :=
  {x : Record V | active N J x = A}

abbrev Slice (T : SimpleGraph V) (A : Finset V) :=
  State (T.comap (fun i : ↑A => i.val))

def points (X : Slice T A) : Finset V := X.val.image Subtype.val

def piece (N : V → Fin d → V) (J : Finset V) (X : Slice T A) :=
  frame N J A ∩ {x : Record V | ∀ i : ↑A, x.1 i [] = true ↔ i ∈ X.val}

def chart (J : Finset V) (X : Slice T A) (x : Record V) := put J (points X) x

variable {X Y : Slice T A}
theorem points_sub (X : Slice T A) : points X ⊆ A := by
  intro i hi
  obtain ⟨j,_,rfl⟩ := mem_image.mp hi
  exact j.property

theorem points_iff {i : ↑A} : i.val ∈ points X ↔ i ∈ X.val :=
  ⟨fun h => by
    obtain ⟨j,hj,he⟩ := mem_image.mp h
    exact Subtype.ext he ▸ hj,fun h => mem_image_of_mem _ h⟩

theorem frame_measurable [Countable V] (N : V → Fin d → V) (J A : Finset V) :
    MeasurableSet (frame N J A) := by
  let F (y : ↑J → Fin d → Bool) := J.filter fun i =>
    if hi : i ∈ J then ∀ k, N i k ∉ J → y ⟨i,hi⟩ k = false else False
  have hm : Measurable (fun x : Record V => fun i : ↑J => fun k => x.1 (N i k) []) := by fun_prop
  have he (x : Record V) : F (fun i k => x.1 (N i k) []) = active N J x := by
    ext i
    by_cases hi : i ∈ J <;> simp [active,F,hi]
  have h := hm ((Set.toFinite {y | F y = A}).measurableSet)
  simpa only [Set.preimage_setOf_eq,he] using h

theorem piece_measurable [Countable V] (N : V → Fin d → V) (J : Finset V) (X : Slice T A) :
    MeasurableSet (piece N J X) := by
  refine (frame_measurable _ _ _).inter ?_
  have hm : Measurable (fun x : Record V => fun i : ↑A => x.1 i []) := by fun_prop
  exact hm ((Set.toFinite {y | ∀ i : ↑A, y i = true ↔ i ∈ X.val}).measurableSet)

theorem Perfect.frame_moves (hx : Perfect N x) (hm : Moves (↑J) x z) :
    z ∈ frame N J A ↔ x ∈ frame N J A := by
  have he : active N J z = active N J x := by
    apply filter_congr
    intro i _
    exact forall_congr' fun j => forall_congr' fun hj =>
      iff_of_eq (congrArg (· = false) (hx.fixed hm hj))
  exact iff_of_eq (congrArg (· = A) he)

theorem Perfect.active_true (hx : Perfect N x) (hN : TreePorts T N)
    (ha : x ∈ frame N J A) (hi : i ∈ J) (hs : x.1 i [] = true) : i ∈ A := by
  rw [← show active N J x = A from ha]
  exact mem_filter.mpr ⟨hi,fun j _ => hx.noConflict hs _ (hN.adj i j).ne⟩

theorem Perfect.valid_chart (hx : Perfect N x) (hN : TreePorts T N) (ha : x ∈ frame N J A)
    (hA : A ⊆ J) (X : Slice T A) : Prescribed N J (points X) x := by
  refine ⟨(points_sub X).trans hA,fun i hi j => ?_⟩
  obtain ⟨u,hu,rfl⟩ := mem_image.mp hi
  have h := hN.adj u.val j
  have h₁ : u.val ∈ active N J x := (congrArg (fun Z : Finset V => u.val ∈ Z)
    (show active N J x = A from ha)).mpr u.property
  refine ⟨?_,(mem_filter.mp h₁).2 j⟩
  intro he
  obtain ⟨k,hk,hk'⟩ := mem_image.mp he
  have hh : T.Adj u k := by rw [hk']; exact h
  exact (SimpleGraph.isIndepSet_iff _).mp X.property hu hk
    (fun e => hh.ne (congrArg Subtype.val e)) hh

theorem Perfect.chart_piece (hx : Perfect N x) (hN : TreePorts T N) (ha : x ∈ frame N J A)
    (hA : A ⊆ J) (X : Slice T A) : chart J X x ∈ piece N J X :=
  ⟨(hx.frame_moves (put_moves ((points_sub X).trans hA) x)).mpr ha,
    fun i => (hx.put_bits (hx.valid_chart hN ha hA X) (hA i.property)).trans points_iff⟩

theorem Perfect.select_piece (hx : Perfect N x) (hN : TreePorts T N) (ha : x ∈ frame N J A) :
    ∃ X : Slice T A, x ∈ piece N J X := by
  let S := univ.filter fun i : ↑A => x.1 i [] = true
  have h : (T.comap (fun i : ↑A => i.val)).IsIndepSet (↑S : Set ↑A) := by
    apply (SimpleGraph.isIndepSet_iff _).mpr
    intro i hi j hj _ hij
    obtain ⟨k,hk⟩ := hN.complete i j hij
    have he := hx.noConflict (mem_filter.mp hi).2 k (hN.adj i k).ne
    rw [hk] at he
    exact Bool.false_ne_true (he.symm.trans (mem_filter.mp hj).2)
  exact ⟨⟨S,h⟩,ha,fun i => (show x.1 i [] = true ↔ i ∈ S by simp [S])⟩

theorem piece_unique (hx : x ∈ piece N J X) (hy : x ∈ piece N J Y) : X = Y := by
  apply Subtype.ext
  ext i
  exact (hx.2 i).symm.trans (hy.2 i)

end
end Transition.Table

#print axioms Transition.Table.Perfect.chart_piece
