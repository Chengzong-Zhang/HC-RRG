import Transition.ExposurePool

namespace Transition
noncomputable section
open Classical
open Finset
variable {n d : ℕ} (S B : Finset (Fin n)) (σ : Bool) (p : Pairing n d)

def candidateVertices : Finset (Fin n) :=
  if σ then untouched B (observe S B σ p) \ S else (univ \ B) \ S

theorem remaining_unexposed (hSB : Disjoint S B)
    (v : Fin n) (hv : v ∈ remaining S B p) (k : Fin d) :
    (v,k) ∉ exposedStubs S B σ p := by
  obtain ⟨hS,hB⟩ := mem_filter.mp hv
  intro h
  rcases h with h | h
  · exact hB k h.1
  · exact Finset.disjoint_left.mp hSB hS h.1

def remainingStubs (hSB : Disjoint S B) :
    ({v // v ∈ remaining S B p} × Fin d) ↪ remainingSource S B σ p :=
  ⟨fun x => ⟨⟨(x.1.val,x.2),remaining_unexposed S B σ p hSB x.1.val x.1.property x.2⟩,
      (mem_filter.mp x.1.property).1⟩,
    fun x y he => by
      have he' := congrArg (fun a : remainingSource S B σ p => a.val.val) he
      change (x.1.val,x.2) = (y.1.val,y.2) at he'
      exact Prod.ext (Subtype.ext (congrArg (fun a : Stub n d => a.1) he'))
        (congrArg (fun a : Stub n d => a.2) he')⟩

theorem remaining_stubs_card (hSB : Disjoint S B) :
    (univ.map (remainingStubs S B σ p hSB)).card = d*(remaining S B p).card := by
  rw [card_map,card_univ,Fintype.card_prod,Fintype.card_coe,Fintype.card_fin,Nat.mul_comm]

theorem candidate_unexposed {v : Fin n} (hv : v ∈ candidateVertices S B σ p) (k : Fin d) :
    (v,k) ∉ exposedStubs S B σ p ∧ v ∉ S ∧ v ∉ B := by
  cases σ
  · simp only [candidateVertices,Bool.false_eq_true,if_false] at hv
    obtain ⟨hvB,hvS⟩ := mem_sdiff.mp hv
    have hB := (mem_sdiff.mp hvB).2
    refine ⟨fun h => ?_,hvS,hB⟩
    rcases h with h | h
    · exact h.2.elim (fun e => Bool.noConfusion e) hvS
    · exact hB h.1
  · simp only [candidateVertices,if_pos rfl,untouched_eq] at hv
    obtain ⟨hv,hS⟩ := mem_sdiff.mp hv
    obtain ⟨_,hB,hN⟩ := mem_filter.mp hv
    refine ⟨fun h => ?_,hS,hB⟩
    exact h.elim (fun h => hN k h.1) (fun h => hB h.1)

def candidateStubs (v : Fin n) (hv : v ∈ candidateVertices S B σ p) :
    Fin d ↪ remainingPool S B σ p :=
  ⟨fun k =>
    let h := candidate_unexposed S B σ p hv k
    ⟨⟨(v,k),h.1⟩,h.2⟩,
    fun _ _ he => congrArg (fun x : remainingPool S B σ p => x.val.val.2) he⟩

theorem candidate_stubs_card (v : Fin n) (hv : v ∈ candidateVertices S B σ p) :
    (univ.map (candidateStubs S B σ p v hv)).card = d := by
  rw [card_map,card_univ,Fintype.card_fin]

theorem candidate_stubs_disjoint {v w : Fin n} (hv : v ∈ candidateVertices S B σ p)
    (hw : w ∈ candidateVertices S B σ p) (hne : v ≠ w) :
    Disjoint (univ.map (candidateStubs S B σ p v hv)) (univ.map (candidateStubs S B σ p w hw)) := by
  apply Finset.disjoint_left.mpr
  intro x hx hx'
  obtain ⟨i,_,he⟩ := mem_map.mp hx
  obtain ⟨j,_,he'⟩ := mem_map.mp hx'
  exact hne (congrArg (fun a : remainingPool S B σ p => a.val.val.1) (he.trans he'.symm))

end
end Transition
