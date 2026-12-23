import Transition.RateRealBalls

namespace Transition.Band
noncomputable section
open Finset Classical
variable {V : Type} {d : ℕ} {N : V → Fin d → V}

def Forward.sites (a : Forward N) : ℕ → V → Fin d → Finset V
  | 0, _, _ => ∅
  | k+1, v, i => insert (N v i) (univ.biUnion (fun j =>
      Forward.sites a k (N v i) (a.next v i j)))

def Forward.front (a : Forward N) : ℕ → V → Fin d → Finset V
  | 0, v, i => {N v i}
  | k+1, v, i => univ.biUnion (fun j => Forward.front a k (N v i) (a.next v i j))

def PartitionAt {m : ℕ} (v : V) (b : Fin m → Finset V) :=
  v ∉ univ.biUnion b ∧ (univ : Finset (Fin m)).toSet.PairwiseDisjoint b

/-- Pure geometry of the regular tree. Nonbacktracking branches are disjoint,
cover their sphere and have their next frontier outside the current ball. -/
structure TreeShape (a : Forward N) : Prop where
  root : ∀ v k, PartitionAt v (a.sites k v)
  child : ∀ v i k, PartitionAt (N v i) (fun j => a.sites k (N v i) (a.next v i j))
  ball : ∀ v k, radius N k v = insert v (univ.biUnion (a.sites k v))
  rim : ∀ v k i, Disjoint (a.front k v i) (radius N k v)

variable {a : Forward N}

theorem Forward.obs_eq (a : Forward N) (s t : V → Bool) (k : ℕ) (v : V) (i : Fin d) :
    a.observed s k v i = a.observed t k v i ↔
      ∀ x ∈ a.sites k v i, s x = t x := by
  induction k generalizing v i with
  | zero => simp [observed,Forward.sites]
  | succ k ih =>
    change (s (N v i),fun j => a.observed s k (N v i) (a.next v i j)) =
      (t (N v i),fun j => a.observed t k (N v i) (a.next v i j)) ↔ _
    simp only [Prod.mk.injEq,funext_iff,ih,Forward.sites,forall_mem_insert,mem_biUnion,mem_univ,
      true_and]
    exact and_congr_right fun _ => ⟨fun h x ⟨j,hj⟩ => h j x hj,
      fun h j x hx => h x ⟨j,hx⟩⟩

theorem TreeShape.size (h : TreeShape a) (k : ℕ) (v : V) (i : Fin d) :
    Fintype.card (depthType d k) = 2^(a.sites k v i).card := by
  induction k generalizing v i with
  | zero => simp [depthType,Forward.sites]
  | succ k ih =>
    change Fintype.card (Bool × (Fin (d-1) → depthType d k)) = _
    have he : (∏ _j : Fin (d-1), Fintype.card (depthType d k)) =
        ∏ j : Fin (d-1), 2^(a.sites k (N v i) (a.next v i j)).card :=
      prod_congr rfl fun j _ => ih (N v i) (a.next v i j)
    simp only [prod_const,card_univ,Fintype.card_fin,prod_pow_eq_pow_sum] at he
    rw [Fintype.card_prod,Fintype.card_bool,Fintype.card_fun,Fintype.card_fin,he,Forward.sites,
      card_insert_of_not_mem (h.child v i k).1,card_biUnion (h.child v i k).2,pow_succ]
    exact mul_comm _ _

theorem TreeShape.ball_eq (h : TreeShape a) (v : V) (k : ℕ) (s t : V → Bool) :
    a.obs v k s = a.obs v k t ↔ ∀ x ∈ radius N (k+2) v, s x = t x := by
  change (s v,fun i => a.observed s (k+2) v i) = (t v,fun i => a.observed t (k+2) v i) ↔ _
  simp only [Prod.mk.injEq,funext_iff,a.obs_eq,h.ball,forall_mem_insert,mem_biUnion,mem_univ,
    true_and]
  exact and_congr_right fun _ => ⟨fun hh x ⟨j,hj⟩ => hh j x hj,
    fun hh j x hx => hh x ⟨j,hx⟩⟩

theorem TreeShape.ball_size (h : TreeShape a) (v : V) (k : ℕ) :
    Fintype.card (BallState d (depthType d k)) = 2^(radius N (k+2) v).card := by
  change Fintype.card (Bool × (Fin d → depthType d (k+2))) = _
  have he : (∏ _j : Fin d, Fintype.card (depthType d (k+2))) =
      ∏ j : Fin d, 2^(a.sites (k+2) v j).card :=
    prod_congr rfl fun j _ => h.size _ v j
  simp only [prod_const,card_univ,Fintype.card_fin,prod_pow_eq_pow_sum] at he
  rw [Fintype.card_prod,Fintype.card_bool,Fintype.card_fun,Fintype.card_fin,he,h.ball,
    card_insert_of_not_mem (h.root v _).1,card_biUnion (h.root v _).2,pow_succ]
  exact mul_comm _ _

def TreeShape.encode (h : TreeShape a) (v : V) (k : ℕ) :
    (↑(radius N (k+2) v) → Bool) ≃ BallState d (depthType d k) :=
  Equiv.ofBijective (fun x => a.obs v k (fillSpin _ x)) (by
    apply (Fintype.bijective_iff_injective_and_card _).mpr
    constructor
    · intro x y he
      funext i
      simpa only [fillSpin,dif_pos i.property] using (h.ball_eq v k _ _).mp he i i.property
    · rw [Fintype.card_fun,Fintype.card_bool,Fintype.card_coe,h.ball_size])

theorem TreeShape.encode_read (h : TreeShape a) (v : V) (k : ℕ) (s : V → Bool) :
    h.encode v k (readSpin _ s) = a.obs v k s :=
  (h.ball_eq v k _ _).mpr (fun i hi => by simp [fillSpin,hi,readSpin])

end
end Transition.Band
#print axioms Transition.Band.TreeShape.encode_read
