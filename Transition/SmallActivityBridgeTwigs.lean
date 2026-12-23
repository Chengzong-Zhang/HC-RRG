import Transition.SmallActivityBridgeToll
import Transition.SmallActivityBridgeEdge
namespace Transition.Table
noncomputable section
open Classical P8Hardcore Finset Filter
open scoped Topology
set_option maxHeartbeats 1000000
variable {V : Type} {B : ℝ}
open Spread Local Band Empirical MeasureTheory BranchPosterior SimpleGraph
variable {d : ℕ} {N : V → Fin d → V} {o : V} {T : SimpleGraph V}
  {a : Forward N} {ν : Measure (Record V)} {μ : Measure (V → Bool)} {l p q : ℝ}
open BranchFiltration
variable {v : V} {i : Fin d}
open BranchHeap
open scoped ENNReal InnerProductSpace
variable {D U : Set V} {f g : Record V → ℝ} {A : Set (Record V)}

def twigs (a : Forward N) (k : ℕ) (v : V) (i : Fin d) :=
  univ.biUnion fun j => a.sites k (N v i) (a.next v i j)

theorem twigs_sub (hs : TreeShape a) (k : ℕ) (v : V) (i : Fin d) :
    (↑(twigs a k v i) : Set V) ⊆ Frond a v i := by
  intro z hz
  obtain ⟨j,_,hj⟩ := mem_biUnion.mp hz
  exact sub_frond hs v i j ⟨k,hj⟩

theorem twigs_iff {z : V} (hs : TreeShape a) :
    z ∈ Frond a v i ↔ ∃ k, z ∈ twigs a k v i := by
  refine ⟨?_,fun ⟨k,hk⟩ => twigs_sub hs k v i hk⟩
  rintro ⟨⟨k,hk⟩,hne⟩
  cases k with
  | zero => simp [Forward.sites] at hk
  | succ k => rw [Forward.sites,mem_insert] at hk;exact ⟨k,hk.resolve_left hne⟩

theorem sites_mono (a : Forward N) (v : V) (i : Fin d) :
    Monotone (fun k => a.sites k v i) := by
  apply monotone_nat_of_le_succ
  intro n
  induction n generalizing v i with
  | zero => simp [Forward.sites]
  | succ n ih =>
    simp only [Forward.sites]
    exact insert_subset_insert _ (by
      intro z hz
      obtain ⟨t,ht,hz⟩ := mem_biUnion.mp hz
      exact mem_biUnion.mpr ⟨t,ht,ih _ _ hz⟩)

theorem twigs_mono (a : Forward N) (v : V) (i : Fin d) :
    Monotone (fun k => twigs a k v i) := by
  intro k r h z hz
  obtain ⟨j,hj,hz⟩ := mem_biUnion.mp hz
  exact mem_biUnion.mpr ⟨j,hj,sites_mono a _ _ h hz⟩

def SplitTest (N : V → Fin d → V) (F : V → Fin d → Record V → ℝ) :=
  (∀ i j, Continuous (F i j)) ∧
    ∀ {m} (G : Graph m) (g : Field G) (R : State G → ℝ) {W : Type} [Fintype W]
      (π : W → V → Fin m), (∀ a, Covers N G (π a)) →
      ∃ Y : State G → Fin m → Fin m → ℝ, ∀ s : State G × W, ∀ i j,
        F i j (draw G g R π s) = Y s.1 (π s.2 i) (π s.2 (N i j))

theorem Balanced.split (h : Balanced N v ν) (hN : ∀ i, Function.Injective (N i))
    {F : V → Fin d → Record V → ℝ} (hf : SplitTest N F)
    (r : Fin d → Fin d) (hr : ∀ j, N (N v j) (r j) = v) (a : Forward N) :
    (∫ t, ∑ j, F v j t ∂ν) = ∫ t, ∑ j, F (N v j) (r j) t ∂ν := by
  let P := fun i j => ∃ k, N i k = j
  let Q := fun i j => if hp : P i j then F i hp.choose else fun _ => 0
  have he (i j) : Q i (N i j) = F i j := by
    have hh : P i (N i j) := ⟨j,rfl⟩
    rw [show Q i (N i j) = _ from dif_pos hh,hN i hh.choose_spec]
  have hq : EdgeTest N Q := by
    refine ⟨fun i j => ?_,?_⟩
    · unfold Q
      split
      · exact hf.1 _ _
      exact continuous_const
    intro m G g R W _ π hπ
    obtain ⟨Y,hY⟩ := hf.2 G g R π hπ
    refine ⟨Y,fun s i j hij => ?_⟩
    have hp : P i j := by
      obtain ⟨k,hk|hk⟩ := hij
      · exact ⟨k,hk⟩
      rw [← hk]; exact a.rev j k
    obtain ⟨k,rfl⟩ := hp
    rw [he,hY]
  have hh := h Q hq
  have he' (j) : Q (N v j) v = F (N v j) (r j) :=
    (congrArg (Q (N v j)) (hr j).symm).trans (he _ _)
  simpa only [Out,rev,he,he'] using hh

section Graph
variable {n : ℕ} {G : Graph n} {π : V → Fin n}

def walkSum (G : Graph n) (f : Fin n → ℝ) : ℕ → Fin n → Fin n → ℝ
  | 0, _, _ => 0
  | k+1, u, w => f w + ∑ z ∈ univ.filter (fun z => G.Adj w z ∧ z ≠ u), walkSum G f k w z

theorem cover_forward (h : Covers N G π) (a : Forward N) (v : V) (i : Fin d) (f : Fin n → ℝ) :
    (∑ j, f (π (N (N v i) (a.next v i j)))) =
      ∑ z ∈ univ.filter (fun z => G.Adj (π (N v i)) z ∧ z ≠ π v), f z := by
  apply sum_bij (fun j _ => π (N (N v i) (a.next v i j)))
  · intro j _
    refine mem_filter.mpr ⟨mem_univ _,h.adj _ _,fun he => ?_⟩
    obtain ⟨k,hk⟩ := a.rev v i
    exact a.away v i j ((congrArg (N _) (h.simple _ (he.trans (congrArg π hk.symm)))).trans hk)
  · exact fun _ _ _ _ he => a.inj _ _ (h.simple _ he)
  · intro z hz
    obtain ⟨_,hz,hz'⟩ := mem_filter.mp hz
    obtain ⟨j,hj⟩ := h.onto _ _ hz
    obtain ⟨k,rfl⟩ := a.onto v i j (fun h' => hz' (hj.symm.trans (congrArg π h')))
    exact ⟨k,mem_univ _,hj⟩
  exact fun _ _ => rfl

theorem sites_sum (h : Covers N G π) (hs : TreeShape a) (v : V) (i : Fin d) (f : Fin n → ℝ) (k : ℕ) :
    (∑ z ∈ a.sites k v i, f (π z)) = walkSum G f k (π v) (π (N v i)) := by
  induction k generalizing v i with
  | zero => simp [Forward.sites,walkSum]
  | succ k ih =>
    rw [Forward.sites,sum_insert (hs.child v i k).1,sum_biUnion (hs.child v i k).2,walkSum]
    simp_rw [ih]
    rw [cover_forward h a v i (walkSum G f k (π (N v i)))]
end Graph
end
end Transition.Table
#print axioms Transition.Table.sites_sum
#print axioms Transition.Table.Balanced.split
