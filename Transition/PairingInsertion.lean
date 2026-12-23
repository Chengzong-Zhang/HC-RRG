import Transition.ExposureWeight
import Transition.PairingCondition
import Transition.Insertion

namespace Transition
noncomputable section
open Classical Finset P8Hardcore
variable {n d : ℕ} (p : SimpleFunctionPairing n d)

theorem pairingAdj (i j : Fin n) :
    (graphOfPairing p).val.Adj i j ↔ ∃ a : Fin d, (p.val.val (i,a)).1 = j :=
  (function_pairing_realizes p).2 i j

theorem noInternalPairs_graph (S : Finset (Fin n)) :
    noInternalPairs S p.val ↔ (graphOfPairing p).val.IsIndepSet (S : Set (Fin n)) := by
  constructor
  · intro h a ha b hb _ hab
    obtain ⟨k,hk⟩ := (pairingAdj p a b).mp hab
    exact h (a,k) ha (hk.symm ▸ hb)
  · intro h x hx hy
    have hAdj : (graphOfPairing p).val.Adj x.1 (p.val.val x).1 :=
      (pairingAdj p _ _).mpr ⟨x.2,by cases x; rfl⟩
    exact h hx hy ((graphOfPairing p).val.ne_of_adj hAdj) hAdj

theorem freeSites_eq_remaining (S B : Finset (Fin n)) :
    freeSites (graphOfPairing p).val S B = remaining S B p.val := by
  ext u
  simp only [freeSites, remaining, mem_filter, pairingAdj]
  refine and_congr_right fun _ => ⟨?_,?_⟩
  · intro h k hk
    exact h _ hk ⟨k,rfl⟩
  · intro h _ hv ⟨k,hk⟩
    exact h k (hk.symm ▸ hv)

theorem candidateVertices_graph (S B : Finset (Fin n)) (σ : Bool) :
    candidateVertices S B σ p.val = candidates (graphOfPairing p).val S σ B := by
  ext v
  cases σ
  · simp [candidateVertices,candidates]
  · simp only [candidateVertices,if_pos rfl,if_true,untouched_eq,candidates,
      mem_sdiff,mem_filter,mem_univ,true_and]
    constructor
    · rintro ⟨⟨hB,h⟩,hS⟩
      refine ⟨hB,hS,fun _ u hu hadj => ?_⟩
      obtain ⟨k,hk⟩ := (pairingAdj p v u).mp hadj.symm
      exact h k (hk.symm ▸ hu)
    · rintro ⟨hB,hS,h⟩
      exact ⟨⟨hB,fun k hk => h trivial _ hk ((pairingAdj p v _).mpr ⟨k,rfl⟩).symm⟩,hS⟩

theorem fullStubHits_graph (S B : Finset (Fin n)) (v : Fin n) :
    fullStubHits S B p.val v =
      ((freeSites (graphOfPairing p).val S B).filter
        fun u => (graphOfPairing p).val.Adj u v).card := by
  unfold fullStubHits
  rw [freeSites_eq_remaining]
  apply card_bij (fun x _ => x.1)
  · intro x hx
    obtain ⟨hx,hv⟩ := mem_filter.mp hx
    exact mem_filter.mpr ⟨(mem_product.mp hx).1,(pairingAdj p _ _).mpr
      ⟨x.2,by cases x; exact hv⟩⟩
  · rintro ⟨u,a⟩ ha ⟨w,b⟩ hb h
    change u = w at h
    subst w
    exact Prod.ext rfl (p.property.2 u ((mem_filter.mp ha).2.trans (mem_filter.mp hb).2.symm))
  · intro u hu
    obtain ⟨hu,hadj⟩ := mem_filter.mp hu
    obtain ⟨a,ha⟩ := (pairingAdj p _ _).mp hadj
    exact ⟨(u,a),mem_filter.mpr ⟨mem_product.mpr ⟨hu,mem_univ _⟩,ha⟩,rfl⟩

theorem insertionSum_graph (S B : Finset (Fin n)) (σ : Bool) (w : ℝ) :
    insertionSum S B σ p.val (1+w)⁻¹ = insertSum (graphOfPairing p).val S σ B w := by
  rw [insertionSum,insertSum,candidateVertices_graph]
  exact sum_congr rfl fun v _ => congrArg ((1+w)⁻¹^·) (fullStubHits_graph p S B v)

end
end Transition
