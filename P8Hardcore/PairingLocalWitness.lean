import P8Hardcore.PairingDenseWitness
import P8Hardcore.PairingRepairCount
import Mathlib.Combinatorics.SimpleGraph.Finite

/-! Induced-edge and embedded-half-edge lemmas reused from P8Hardcore.LocalGraphWitness
and P8Hardcore.PairingLocalEvent. -/

namespace P8Hardcore

noncomputable section
open Classical

variable {V : Type*} [Fintype V] (G : SimpleGraph V)

/-- Edges of the original graph with both endpoints in the designated set. -/
def inducedEdges (S : Finset V) : Finset (Sym2 V) := G.edgeFinset ∩ S.sym2

theorem mem_inducedEdges {S : Finset V} {x y : V} :
    Sym2.mk (x, y) ∈ inducedEdges G S ↔ G.Adj x y ∧ x ∈ S ∧ y ∈ S := by
  simp only [inducedEdges, Finset.mem_inter, SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet,
    Finset.mk_mem_sym2_iff]

end
end P8Hardcore

namespace P8Hardcore.Pairing
noncomputable section
open Classical

variable {n d : ℕ}

private theorem realize_induced_edge {G : Graph n} {p : Pairing (HalfEdge n d)}
    (hp : Realizes G p) (S : Finset (Fin n)) (w : Sym2 (Fin n)) (hw : w ∈ inducedEdges G S) :
    ∃ z : HalfEdge n d × HalfEdge n d, z.1.1 ∈ S ∧ z.2.1 ∈ S ∧
      p.val z.1 = z.2 ∧ Sym2.mk (z.1.1, z.2.1) = w := by
  induction w using Sym2.ind with | h i j =>
    obtain ⟨hij, hi, hj⟩ := (mem_inducedEdges G).mp hw
    obtain ⟨a, ha⟩ := (hp.2 i j).mp hij
    exact ⟨⟨(i, a), p.val (i, a)⟩, hi, ha.symm ▸ hj, rfl, by rw [ha]⟩

private def flipPairing (k : ℕ) : Pairing (Fin k × Bool) := by
  let f (x : Fin k × Bool) := (x.1, !x.2)
  have hf : Function.Involutive f := by rintro ⟨i, b⟩; cases b <;> rfl
  exact ⟨hf.toPerm f, hf, fun x h => by
    obtain ⟨i, b⟩ := x
    cases b <;> cases (congrArg Prod.snd h)⟩

/-- A dense induced simple subgraph supplies distinct matched half-edges
within the specified vertex support. -/
theorem embeddedPairs_of_inducedEdges {G : Graph n} {p : Pairing (HalfEdge n d)}
    (hp : Realizes G p) (S : Finset (Fin n)) (k : ℕ) (hk : k ≤ (inducedEdges G S).card) :
    ∃ (e : Fin (2 * k) ↪ S × Fin d) (q : Pairing (Fin (2 * k))),
      ∀ x, p.val (((Function.Embedding.subtype (· ∈ S)).prodMap
        (Function.Embedding.refl (Fin d))) (e x)) =
        ((Function.Embedding.subtype (· ∈ S)).prodMap (Function.Embedding.refl (Fin d))) (e (q.val x)) := by
  let J := inducedEdges G S
  let u : Fin k ↪ J := (Fin.castLEEmb hk).trans J.equivFin.symm.toEmbedding
  let z (i : Fin k) : HalfEdge n d × HalfEdge n d :=
    Classical.choose (realize_induced_edge hp S (u i).val (u i).property)
  have hz (i : Fin k) : (z i).1.1 ∈ S ∧ (z i).2.1 ∈ S ∧
      p.val (z i).1 = (z i).2 ∧ Sym2.mk ((z i).1.1, (z i).2.1) = (u i).val :=
    Classical.choose_spec (realize_induced_edge hp S (u i).val (u i).property)
  let f (x : Fin k × Bool) : HalfEdge n d := if x.2 then (z x.1).2 else (z x.1).1
  have hmatch (x : Fin k × Bool) : p.val (f x) = f ((flipPairing k).val x) := by
    obtain ⟨i, b⟩ := x
    cases b
    · exact (hz i).2.2.1
    · change p.val (z i).2 = (z i).1
      rw [← (hz i).2.2.1, p.property.1]
  have hkey (x : Fin k × Bool) : Sym2.mk ((f x).1, (p.val (f x)).1) = (u x.1).val := by
    obtain ⟨i, b⟩ := x
    rw [hmatch]
    cases b
    · exact (hz i).2.2.2
    · exact Sym2.eq_swap.trans (hz i).2.2.2
  have hf : Function.Injective f := by
    rintro ⟨i, b⟩ ⟨j, c⟩ he
    have hij : i = j := u.injective (Subtype.ext
      ((hkey (i, b)).symm.trans ((congrArg
        (fun e : HalfEdge n d => Sym2.mk (e.1, (p.val e).1)) he).trans (hkey (j, c)))))
    subst j
    have hn : (z i).1 ≠ (z i).2 := fun h => p.property.2 _ ((hz i).2.2.1.trans h.symm)
    cases b <;> cases c
    · rfl
    · exact (hn he).elim
    · exact (hn he.symm).elim
    · rfl
  have hS (x : Fin k × Bool) : (f x).1 ∈ S := by
    obtain ⟨i, b⟩ := x
    cases b
    · exact (hz i).1
    · exact (hz i).2.1
  let v : S ↪ Fin n := Function.Embedding.subtype _
  let g (x : Fin k × Bool) : S × Fin d := (⟨(f x).1, hS x⟩, (f x).2)
  have hg (x : Fin k × Bool) : v.prodMap (Function.Embedding.refl (Fin d)) (g x) = f x := by
    rfl
  let e : (Fin k × Bool) ↪ S × Fin d :=
    ⟨g, fun x y he => hf ((hg x).symm.trans ((congrArg
      (v.prodMap (Function.Embedding.refl (Fin d))) he).trans (hg y)))⟩
  let t : (Fin k × Bool) ≃ Fin (2 * k) := Fintype.equivFinOfCardEq (by simp [Nat.mul_comm])
  let q := transportPairing t (flipPairing k)
  refine ⟨t.symm.toEmbedding.trans e, q, ?_⟩
  intro y
  obtain ⟨x, rfl⟩ := t.surjective y
  change p.val (v.prodMap (Function.Embedding.refl (Fin d)) (g (t.symm (t x)))) =
    v.prodMap (Function.Embedding.refl (Fin d)) (g (t.symm (q.val (t x))))
  rw [transportPairing_apply, Equiv.symm_apply_apply, Equiv.symm_apply_apply, hg, hg]
  exact hmatch x

/-- A dense induced simple subgraph supplies the distinct half-edges of
an embedded pairing witness, without counting any prescribed pair twice. -/
theorem hasDensePairingWitness_of_edges {G : Graph n} {p : Pairing (HalfEdge n d)}
    (hp : Realizes G p) (S : Finset (Fin n)) (k : ℕ) (hk : k ≤ (inducedEdges G S).card) :
    HasDensePairingWitness p S.card k := by
  obtain ⟨e, q, he⟩ := embeddedPairs_of_inducedEdges hp S k hk
  let v : Fin S.card ↪ Fin n := S.equivFin.symm.toEmbedding.trans (Function.Embedding.subtype _)
  let f := S.equivFin.toEmbedding.prodMap (Function.Embedding.refl (Fin d))
  have h (z : S × Fin d) :
      (v.prodMap (Function.Embedding.refl (Fin d))) (f z) = (z.1.val, z.2) := by
    exact Prod.ext (congrArg Subtype.val (S.equivFin.symm_apply_apply z.1)) rfl
  refine ⟨v, e.trans f, q, fun x => ?_⟩
  change p.val ((v.prodMap (Function.Embedding.refl (Fin d))) (f (e x))) =
    (v.prodMap (Function.Embedding.refl (Fin d))) (f (e (q.val x)))
  rw [h, h]
  exact he x

/-- A joint failure probability over simple pairings is bounded by the
unconditional pairing probability of any witness to failure. -/
theorem simpleAndFailureProbability_le_witness (event : Graph n → Prop)
    (bad : Pairing (HalfEdge n d) → Prop)
    (hbad : ∀ p : SimplePairing n d, ¬event (graphOfSimplePairing p).val → bad p.val) :
    simpleAndFailureProbability d n event ≤ uniformPairingProb bad := by
  let A := {p : SimplePairing n d // ¬event (graphOfSimplePairing p).val}
  let B := {p : Pairing (HalfEdge n d) // bad p}
  let e : A ↪ B :=
    ⟨fun p => ⟨p.val.val, hbad p.val p.property⟩, fun _ _ he =>
      Subtype.ext (Subtype.ext (congrArg (fun z : B => z.val) he))⟩
  have hc : simplePairingCount d n (fun G => ¬event G) = Fintype.card A := by
    unfold A simplePairingCount
    rw [Fintype.card_subtype]
    apply congrArg Finset.card
    ext p
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  rw [uniformPairingProb_eq_card, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
    simpleAndFailureProbability, hc]
  exact div_le_div_of_nonneg_right (by exact_mod_cast Fintype.card_le_of_injective e e.injective)
    (Nat.cast_nonneg _)

end
end P8Hardcore.Pairing

