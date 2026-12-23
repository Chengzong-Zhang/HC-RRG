import Transition.SmallActivityBridgeFrond
namespace Transition.BranchHeap
open Classical SimpleGraph Function Finset Band Table BranchFiltration
noncomputable section
set_option maxHeartbeats 1000000
variable {V : Type} {d : ℕ} {T : SimpleGraph V} {N : V → Fin d → V}
  {v w : V}

namespace Chart
abbrev Addr (d : ℕ) := Option (Fin d × ℕ)

variable (a : Forward N) (hb : 0 < d-1)
def decode (v : V) (π : Equiv.Perm (Fin d)) : Addr d → V
  | none => v
  | some (i,n) => (Heap.build a v (π i) hb).vertex n

theorem side (v : V) (π : Equiv.Perm (Fin d)) (i : Fin d) (n : ℕ) :
    decode a hb v π (some (i,n)) ∈ Side a v (π i) := by
  rw [← (Heap.build a v (π i) hb).range_vertex]
  exact ⟨n,rfl⟩

theorem inj (hs : TreeShape a) (v : V) (π : Equiv.Perm (Fin d)) :
    Injective (decode a hb v π) := by
  rintro (_|⟨i,n⟩) (_|⟨j,m⟩) he
  · rfl
  · have hx := side a hb v π j m
    rw [← he] at hx
    exact (parent_out hs v _ hx).elim
  · have hx := side a hb v π i n
    rw [he] at hx
    exact (parent_out hs v _ hx).elim
  have hij : i = j := by
    by_contra hn
    have hx := side a hb v π i n
    rw [he] at hx
    exact Set.disjoint_left.mp (side_disjoint hs v (π.injective.ne hn)) hx (side a hb v π j m)
  subst j
  have hnm : n = m := (Heap.build a v (π i) hb).vertex_injective hs he
  rw [hnm]

theorem onto (hT : T.IsTree) (hN : TreePorts T N) (v : V) (π : Equiv.Perm (Fin d)) :
    Surjective (decode a hb v π) := by
  intro z
  obtain ⟨p⟩ := hT.1 v z
  have hh := (radius_path hN p.length v z).mpr ⟨p,le_rfl⟩
  rw [(treeShape_of_isAcyclic hN a hT.2).ball,mem_insert] at hh
  rcases hh with rfl|hh
  · exact ⟨none,rfl⟩
  obtain ⟨k,_,hk⟩ := mem_biUnion.mp hh
  obtain ⟨i,rfl⟩ := π.surjective k
  obtain ⟨n,hn⟩ := (show z ∈ Set.range (Heap.build a v (π i) hb).vertex from by
    rw [Heap.range_vertex]; exact ⟨_,hk⟩)
  exact ⟨some (i,n),hn⟩

theorem adj (hN : TreePorts T N) (hs : TreeShape a)
    (v w : V) (π τ : Equiv.Perm (Fin d)) (x y : Addr d)
    (ha : T.Adj (decode a hb v π x) (decode a hb v π y)) :
    T.Adj (decode a hb w τ x) (decode a hb w τ y) := by
  have hf := inj a hb hs v π
  rcases x with _|⟨i,n⟩
  · obtain ⟨k,hk⟩ := hN.complete v _ ha
    obtain ⟨i,rfl⟩ := π.surjective k
    have he : some (i,0) = y := hf ((Heap.build a v (π i) hb).vertex_zero.trans hk)
    subst y
    simp only [decode,Heap.vertex_zero]
    exact hN.adj _ _
  let H := Heap.build a v (π i) hb
  let K := Heap.build a w (τ i) hb
  change T.Adj (H.vertex n) _ at ha
  change T.Adj (K.vertex n) _
  by_cases he : decode a hb v π y = H.prev n
  · rcases Nat.eq_zero_or_pos n with rfl|hn
    · have hy : y = none := hf (he.trans H.start)
      subst y
      rw [K.vertex_zero]
      exact (hN.adj _ _).symm
    obtain ⟨⟨m,j⟩,hm,_⟩ := siblings_are_a_partition hb hn
    change child (d-1) m j = n at hm
    subst n
    have hy : y = some (i,m) := hf (he.trans (H.step _ _))
    subst y
    rw [K.vertex_child]
    exact (hN.adj _ _).symm
  obtain ⟨k,hk⟩ := hN.complete (H.vertex n) _ ha
  obtain ⟨j,rfl⟩ := a.onto (H.prev n) (H.port n) k (fun hf => he (hk.symm.trans hf))
  have hy : some (i,child (d-1) n j) = y := hf ((H.vertex_child n j).trans hk)
  subst y
  change T.Adj (K.vertex n) (K.vertex (child (d-1) n j))
  rw [K.vertex_child]
  exact hN.adj _ _

end Chart

theorem swap_ends (hT : T.IsTree) (hN : TreePorts T N) (hd : 3 ≤ d)
    (h : T.Adj v w) : ∃ e : T ≃g T, e v = w ∧ e w = v := by
  obtain ⟨i,hi⟩ := hN.complete v w h
  obtain ⟨j,hj⟩ := hN.complete w v h.symm
  obtain ⟨a⟩ := hN.forward
  have hs := treeShape_of_isAcyclic hN a hT.2
  have hb : 0 < d-1 := by omega
  let π : Equiv.Perm (Fin d) := Equiv.refl _
  let τ : Equiv.Perm (Fin d) := Equiv.swap i j
  let f := Equiv.ofBijective (Chart.decode a hb v π)
    ⟨Chart.inj a hb hs _ _,Chart.onto a hb hT hN _ _⟩
  let g := Equiv.ofBijective (Chart.decode a hb w τ)
    ⟨Chart.inj a hb hs _ _,Chart.onto a hb hT hN _ _⟩
  let φ := f.symm.trans g
  have he (x : Chart.Addr d) : φ (f x) = g x := by
    change g (f.symm (f x)) = g x
    rw [f.symm_apply_apply]
  have ha (x y : V) : T.Adj (φ x) (φ y) ↔ T.Adj x y := by
    obtain ⟨s,rfl⟩ := f.surjective x
    obtain ⟨t,rfl⟩ := f.surjective y
    rw [he,he]
    exact ⟨Chart.adj a hb hN hs w v τ π s t,Chart.adj a hb hN hs v w π τ s t⟩
  refine ⟨⟨φ,fun {_ _} => ha _ _⟩,he none,?_⟩
  have hf : f (some (i,0)) = w := (Heap.build a v (π i) hb).vertex_zero.trans hi
  have hg : g (some (i,0)) = v := by
    apply (Heap.build a w (τ i) hb).vertex_zero.trans
    simpa [τ] using hj
  exact (congrArg φ hf.symm).trans ((he _).trans hg)

end
end Transition.BranchHeap
#print axioms Transition.BranchHeap.swap_ends
