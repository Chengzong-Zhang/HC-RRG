import Transition.EmpiricalNeighborhood
import Transition.SmallActivityMarks
import P8Hardcore.PairingLocalWitness

namespace Transition.Empirical
open Classical P8Hardcore Finset Part
noncomputable section

variable {n d m k : ℕ}

def prescribedOn (S : Finset (Fin n)) (k : ℕ) (p : P8Hardcore.Pairing (HalfEdge n d)) : Prop :=
  ∃ (e : Fin (2*k) ↪ S × Fin d) (q : P8Hardcore.Pairing (Fin (2*k))),
    let v := (Function.Embedding.subtype (· ∈ S)).prodMap (Function.Embedding.refl (Fin d))
    ∀ x, p.val (v (e x)) = v (e (q.val x))

theorem prescribedOn_probability (S : Finset (Fin n)) (hN : n*d = 2*m) (hk : 2*k ≤ m) :
    P8Hardcore.Pairing.uniformPairingProb (prescribedOn (d := d) S k) ≤
      ((S.card*d:ℕ):ℝ)^(2*k) * Fintype.card (P8Hardcore.Pairing (Fin (2*k))) *
        (1/(m:ℝ))^k := by
  let J := (Fin (2*k) ↪ S × Fin d) × P8Hardcore.Pairing (Fin (2*k))
  let v := (Function.Embedding.subtype (· ∈ S)).prodMap (Function.Embedding.refl (Fin d))
  let e (j : J) := j.1.trans v
  let hit (j : J) (p : P8Hardcore.Pairing (HalfEdge n d)) :=
    ∀ x, p.val (e j x) = e j (j.2.val x)
  have hE : prescribedOn (d := d) S k = fun p => ∃ j ∈ (univ : Finset J), hit j p := by
    funext p
    exact propext ⟨fun ⟨a,b,h⟩ => ⟨(a,b),mem_univ _,h⟩, fun ⟨j,_,hj⟩ => ⟨j.1,j.2,hj⟩⟩
  have hcard : Fintype.card (HalfEdge n d) = 2*m := by simpa [HalfEdge] using hN
  have hJ : Fintype.card J ≤ (S.card*d)^(2*k) * Fintype.card (P8Hardcore.Pairing (Fin (2*k))) := by
    have h := Fintype.card_le_of_injective
      (fun e : Fin (2*k) ↪ S × Fin d => (e : Fin (2*k) → S × Fin d))
      (fun x y h => Function.Embedding.ext (congrFun h))
    rw [Fintype.card_fun,Fintype.card_prod,Fintype.card_fin,Fintype.card_fin,Fintype.card_coe] at h
    exact (Fintype.card_prod _ _).trans_le (Nat.mul_le_mul_right _ h)
  rw [hE]
  calc
    _ ≤ ∑ j : J, P8Hardcore.Pairing.uniformPairingProb (hit j) :=
      P8Hardcore.Pairing.uniformPairingProb_union_le univ _
    _ ≤ ∑ _ : J, (1/(m:ℝ))^k :=
      sum_le_sum fun j _ => P8Hardcore.Pairing.uniformPairingProb_embedded_pairs hcard hk (e j) j.2
    _ ≤ _ := by
      rw [sum_const,card_univ,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hJ) (by positivity)

theorem regular_support_pairing_bound (S : Finset (Fin n)) (hN : n*d = 2*m) (hk : 2*k ≤ m) :
    simpleAndFailureProbability d n (fun G => (inducedEdges G S).card < k) ≤
      ((S.card*d:ℕ):ℝ)^(2*k) * Fintype.card (P8Hardcore.Pairing (Fin (2*k))) *
        (1/(m:ℝ))^k := by
  refine (P8Hardcore.Pairing.simpleAndFailureProbability_le_witness _
    (prescribedOn (d := d) S k) ?_).trans (prescribedOn_probability S hN hk)
  intro p hp
  exact P8Hardcore.Pairing.embeddedPairs_of_inducedEdges p.property.choose_spec S k (le_of_not_gt hp)

end
end Transition.Empirical

#print axioms Transition.Empirical.regular_support_pairing_bound
