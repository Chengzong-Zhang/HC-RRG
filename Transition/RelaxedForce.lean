import Transition.RelaxedLayer
namespace Transition.Relaxed
open P8Hardcore Finset Transition.ExitPath
noncomputable section
open Classical
variable {V : Type*} [Fintype V] (G : SimpleGraph V) (S X : State G) (hs : S.val ⊆ X.val)
include hs in
theorem isolated (i : V) (hi : i ∈ X.val \ S.val) (k : V) : ¬ (graph G S).Adj i k := by
  intro ha
  obtain ⟨hx,hn⟩ := mem_sdiff.mp hi
  exact (SimpleGraph.isIndepSet_iff _).mp X.property hx
    (hs (ha.2.resolve_left hn)) ha.1.ne ha.1

def joined (hs : S.val ⊆ X.val) (Y : State (graph G S)) : State (graph G S) :=
  ⟨Y.val ∪ (X.val \ S.val), (SimpleGraph.isIndepSet_iff _).mpr (by
    intro i hi k hk hik ha
    have h1 := (mem_union.mp hi).resolve_right (fun h => isolated G S X hs i h k ha)
    have h2 := (mem_union.mp hk).resolve_right (fun h => isolated G S X hs k h i ha.symm)
    exact (SimpleGraph.isIndepSet_iff _).mp Y.property h1 h2 hik ha)⟩

def tagged (hs : S.val ⊆ X.val) (Y : State (graph G S)) :
    State (graph G S) × ↥(X.val \ S.val).powerset :=
  (joined G S X hs Y, ⟨Y.val ∩ (X.val \ S.val),mem_powerset.mpr inter_subset_right⟩)

theorem tagged_injective : Function.Injective (tagged G S X hs) := by
  intro Y Z h
  have h1 : Y.val ∪ (X.val \ S.val) = Z.val ∪ (X.val \ S.val) :=
    congrArg (fun p => p.1.val) h
  have h2 : Y.val ∩ (X.val \ S.val) = Z.val ∩ (X.val \ S.val) :=
    congrArg (fun p => p.2.val) h
  apply Subtype.ext
  ext i
  by_cases hi : i ∈ X.val \ S.val
  · simpa [hi] using (show i ∈ Y.val ∩ (X.val \ S.val) ↔ i ∈ Z.val ∩ (X.val \ S.val) by rw [h2])
  · simpa [hi] using (show i ∈ Y.val ∪ (X.val \ S.val) ↔ i ∈ Z.val ∪ (X.val \ S.val) by rw [h1])

theorem joined_retain {i j : ℕ} (hj : i + (X.val \ S.val).card ≤ j)
    (Y : State (graph G S)) (hy : shell G S i Y) :
    retain G S j X (joined G S X hs Y) := by
  have hh : (joined G S X hs Y).val \ S.val ⊆ (Y.val \ S.val) ∪ (X.val \ S.val) := by
    intro k hk
    obtain ⟨ha,hb⟩ := mem_sdiff.mp hk
    exact mem_union.mpr ((mem_union.mp ha).imp_left (fun h => mem_sdiff.mpr ⟨h,hb⟩))
  refine ⟨(card_le_card hh).trans ((card_union_le _ _).trans ?_),subset_union_right⟩
  unfold shell at hy
  rwa [hy]

include hs in
/-- §5. The tag records precisely which forced bits were already occupied. -/
theorem retain_inner {z : ℝ} (hz : 1 ≤ z) {i j : ℕ} (hj : i + (X.val \ S.val).card ≤ j) :
    raw G S (fun _ => z) (shell G S i) ≤
      (2:ℝ)^(X.val \ S.val).card * raw G S (fun _ => z) (retain G S j X) := by
  let A := univ.filter (shell G S i)
  let T := ↥(X.val \ S.val).powerset
  let f := fun Y : ↥A => tagged G S X hs Y.val
  let w := weight (graph G S) (fun _ => z)
  have hinj : Function.Injective f := (tagged_injective G S X hs).comp Subtype.val_injective
  have hm : ∀ y : ↥A, retain G S j X (f y).1 :=
    fun y => joined_retain G S X hs hj y.val (mem_filter.mp y.property).2
  have hp : 0 ≤ z := le_trans zero_le_one hz
  have hub := weighted_injection (E:=fun p : State (graph G S) × T => retain G S j X p.1)
    f hinj hm (fun p => w p.1) (fun p => prod_nonneg fun _ _ => hp)
  refine le_trans ?_ (hub.trans (le_of_eq ?_))
  · rw [raw,← sum_attach]
    refine sum_le_sum fun Y _ => ?_
    simp only [w,weight,prod_const]
    exact pow_le_pow_right₀ hz (card_le_card subset_union_left)
  · rw [sum_filter,Fintype.sum_prod_type,raw,sum_filter,mul_sum]
    refine sum_congr rfl fun Y _ => ?_
    simp only [sum_const,card_univ,nsmul_eq_mul,T,Fintype.card_coe,card_powerset,Nat.cast_pow,
      Nat.cast_ofNat,w]
end
end Transition.Relaxed
