import Transition.SmallActivityBridgeGeneration
namespace Transition.Table
noncomputable section
open Classical P8Hardcore Finset Filter
open scoped Topology
set_option maxHeartbeats 1000000
variable {V : Type} {B : ℝ}
open Spread Local Band Empirical MeasureTheory BranchPosterior SimpleGraph
variable {d : ℕ} {N : V → Fin d → V} {o : V} {T : SimpleGraph V}
  {a : Forward N} {ν : Measure (Record V)} {μ : Measure (V → Bool)} {l p q : ℝ}
open TreeLaw

def Outside (A : Set (V → Bool)) (B : Set V) :=
  ∃ S : Finset V, Pattern S A ∧ ∀ i ∈ S, i ∉ B

theorem Outside.mono {A : Set (V → Bool)} {B D : Set V}
    (h : Outside A B) (hd : D ⊆ B) : Outside A D := by
  obtain ⟨S,hS,hs⟩ := h
  exact ⟨S,hS,fun i hi hi' => hs i hi (hd hi')⟩

theorem Outside.inter {A D : Set (V → Bool)} {B : Set V}
    (h : Outside A B) (g : Outside D B) : Outside (A ∩ D) B := by
  obtain ⟨S,hS,hs⟩ := h
  obtain ⟨R,hR,hr⟩ := g
  refine ⟨S ∪ R,hS.inter hR,fun i hi => ?_⟩
  exact (mem_union.mp hi).elim (hs i) (hr i)

theorem Outside.bit {B : Set V} {v : V} (hv : v ∉ B) (c : Bool) :
    Outside {s : V → Bool | s v = c} B :=
  ⟨{v},bit_pattern v c,by simpa using hv⟩

theorem Pattern.measurable {A : Set (V → Bool)} {S : Finset V} (h : Pattern S A) :
    MeasurableSet A := by
  rcases A.eq_empty_or_nonempty with rfl|⟨t,ht⟩
  · exact MeasurableSet.empty
  rw [h t ht,event_read]
  exact Band.read_measurable _ _

structure Markov (T : SimpleGraph V) (N : V → Fin d → V) (a : Forward N)
    (μ : Measure (V → Bool)) (l p q : ℝ) : Prop where
  ports : TreePorts T N
  tree : T.IsTree
  prob : IsProbabilityMeasure μ
  activity : 0 < l
  marginal : ∀ v, μ.real {s | s v = true} = p
  pos : 0 < q
  lt : q < 1
  fix : l*(1-q)^(d-1)*(1-q) = q
  child : ∀ v i (A : Set (V → Bool)) (c b : Bool), Outside A (Side a v i) →
    (∀ s ∈ A, s v = c) →
    μ.real (A ∩ {s | s (N v i) = b}) =
      μ.real A * (if b then (if c then 0 else q) else 1-(if c then 0 else q))

theorem markov_model (hd : 0 < d) (hN : TreePorts T N) (hT : T.IsTree)
    [IsProbabilityMeasure μ] (hl : 0 < l) (hm : TreeMarkovLaw T d μ l)
    (a : Forward N) :
    ∃ p q, p = q/(1+q) ∧ Markov T N a μ l p q := by
  obtain ⟨p,hp,hp',he,h⟩ := hm
  let q := p/(1-p)
  have hp₀ : 0 < 1-p := by linarith only [hp']
  have hq : 0 < q := div_pos hp hp₀
  refine ⟨p,q,?_,hN,hT,inferInstance,hl,fun v => (h v).1,hq,
    (div_lt_one hp₀).mpr (by linarith only [hp']),?_,?_⟩
  · apply (eq_div_iff (by positivity : 1+q ≠ 0)).mpr
    unfold q
    field_simp
  · rw [mul_assoc,← pow_succ,Nat.sub_add_cancel hd]
    exact (eq_div_iff hp₀.ne').mpr (by rw [mul_right_comm];exact he.symm)
  intro v i A c b ho hc
  rcases A.eq_empty_or_nonempty with rfl|⟨t,ht⟩
  · simp
  obtain ⟨S,hS,hs⟩ := ho
  have hv : v ∉ Side a v i := parent_out (treeShape_of_isAcyclic hN a hT.2) v i
  have hh : A = event (insert v S) t := by
    rw [event_insert]
    ext s
    exact ⟨fun hx => ⟨show s ∈ event S t by rw [← hS t ht]; exact hx,(hc s hx).trans (hc t ht).symm⟩,
      fun hx => (hS t ht).symm ▸ (show s ∈ event S t from hx.1)⟩
  have hi (z) (hz : z ∈ insert v S) (u : T.Walk (N v i) z)
      (hu : (Walk.cons (hN.adj v i) u).IsPath) : False := by
    have hm : z ∈ Side a v i := ⟨u.length+1,(sites_path hN a hT.2 _ _ _ _).mpr
      ⟨u,hu,Nat.lt_succ_self _⟩⟩
    rcases mem_insert.mp hz with rfl|hz'
    · exact hv hm
    exact hs z hz' hm
  rw [hh]
  have h' := (h v).2 _ (hN.adj v i) _ (mem_insert_self _ S) hi (fun j => t j) b
  simpa only [hc t ht,q] using h'
end
end Transition.Table
#print axioms Transition.Table.markov_model