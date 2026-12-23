import Transition.RelaxedUnion
import Transition.LayerProbability
import Transition.Normalize
namespace Transition.Relaxed
open Real Filter P8Hardcore Finset
noncomputable section
open Classical
variable {n d m j : ℕ} {β E a : ℝ}

theorem remaining_simple (p : SimpleFunctionPairing n d) (S B : Finset (Fin n)) :
    remaining S B p.val = freeSites (graphOfPairing p).val S B := by
  ext v
  simp only [remaining,freeSites,mem_filter]
  apply and_congr_right
  intro _
  constructor
  · intro h k hk hA
    obtain ⟨i,he⟩ := ((function_pairing_realizes p).2 v k).mp hA
    change (p.val.val (v,i)).1 = k at he
    exact h i (he.symm ▸ hk)
  · intro h i hk
    exact h _ hk (((function_pairing_realizes p).2 v _).mpr ⟨i,rfl⟩)

theorem layer_facts {V : Type} [Fintype V] {G : SimpleGraph V} {S B : Finset V}
    {σ : Bool} (hb : B ∈ layers G S σ j) :
    B.card = j ∧ Disjoint B S ∧ (σ = true → G.IsIndepSet (B : Set V)) :=
  (mem_filter.mp hb).2

set_option maxHeartbeats 800000 in
theorem pair_sum_bound (p : SimpleFunctionPairing n d) (S : State (graphOfPairing p).val)
    (σ : Bool) (hS : S.val.card = m)
    (f : Finset (Fin n) → ℝ) (g : Finset (Fin n) × Finset (Fin n) → ℝ)
    (hg : ∀ X, 0 ≤ g X)
    (hf : ∀ B : Finset (Fin n), B.card = j → Disjoint S.val B → noInternalPairs S.val p.val →
      (σ = true → noInternalPairs B p.val) → f B ≤ g (S.val,B)) :
    ∑ B ∈ layers (graphOfPairing p).val S.val σ j, f B ≤
      ∑ X ∈ (((univ : Finset (Fin n)).powersetCard m) ×ˢ
        ((univ : Finset (Fin n)).powersetCard j)).filter (fun x => Disjoint x.1 x.2), g X := by
  let I := layers (graphOfPairing p).val S.val σ j
  let t := fun B : Finset (Fin n) => (S.val,B)
  have ht : Function.Injective t := fun _ _ h => congrArg Prod.snd h
  refine le_trans (b:=(∑ B ∈ I, g (t B))) ?_ ?_
  · apply sum_le_sum
    intro B hB
    obtain ⟨hj,hdis,hi⟩ := layer_facts hB
    exact hf B hj hdis.symm (no_pairs p S.val S.property) (fun h => no_pairs p B (hi h))
  · rw [← sum_image (f:=g) ht.injOn]
    apply sum_le_sum_of_subset_of_nonneg _ (fun X _ _ => hg X)
    intro X hx
    obtain ⟨B,hB,rfl⟩ := mem_image.mp hx
    obtain ⟨hj,hdis,_⟩ := layer_facts hB
    exact mem_filter.mpr ⟨mem_product.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _,hS⟩,
      mem_powersetCard.mpr ⟨subset_univ _,hj⟩⟩,hdis.symm⟩

def refAt (n d m j : ℕ) (σ : Bool) (b : ℝ) :=
  (n:ℝ)^j / j.factorial * exp (-(if σ then (j:ℝ)^2 else 0)/(2*N n d)) * (1+exp b)^m

theorem refAt_eq (S : Finset (Fin n)) (hs : S.card = m) (σ : Bool) (b : ℝ) :
    refAt n d m j σ b = refMass S σ j (N n d) b := by
  simp only [refAt,refMass,Fintype.card_fin,hs]

theorem refAt_pos (hn : 0 < n) (σ : Bool) (b : ℝ) : 0 < refAt n d m j σ b := by
  have h := Nat.factorial_pos j
  unfold refAt
  positivity

theorem pair_markov (f : Transition.Pairing n d → ℝ) (hf : ∀ p, 0 ≤ f p)
    {R : ℝ} (hR : 0 < R)
    (h : (∑ p, f p) / Fintype.card (Transition.Pairing n d) ≤
      ((n:ℝ)*d+1)^4 * exp (N n d*(E-a)) * R) :
    uniformFunctionPairingProb n d (fun p => exp (N n d*E) * R ≤ f p) ≤
      ((n:ℝ)*d+1)^4 * exp (-(N n d*a)) := by
  refine (pairingProb_markov f hf (by positivity : 0 < exp (N n d*E) * R)).trans ?_
  rw [div_le_iff₀ (by positivity)]
  refine h.trans_eq ?_
  rw [mul_sub,sub_eq_add_neg,exp_add]
  ring
end
end Transition.Relaxed
