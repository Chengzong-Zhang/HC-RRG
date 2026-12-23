import Transition.SmallActivityGreenBlocks
import Transition.SmallActivityComap
namespace Transition.Green
open P8Hardcore Finset Real Local
noncomputable section
open Classical
set_option maxHeartbeats 850000
variable {V : Type} [Fintype V] (G : SimpleGraph V) (u σ : V → ℝ)
open SimpleGraph

def Pseudoforest := ∀ x : V, SingleCycle (G.comap (fun y : {y // G.Reachable x y} => y.val))

omit [Fintype V] in
theorem pseudo_comap {W : Type} (hp : Pseudoforest G) (f : W → V) (hf : Function.Injective f) :
    Pseudoforest (G.comap f) := by
  intro x
  let r : G.comap f →g G := ⟨f,fun h => h⟩
  let b := fun y : {y // (G.comap f).Reachable x y} =>
    (⟨f y.val,y.property.map r⟩ : {y // G.Reachable (f x) y})
  exact cycle_comap _ b (fun i j h => Subtype.ext (hf (congrArg Subtype.val h))) (hp (f x))

omit [Fintype V] in
theorem pseudo_of_single (hp : SingleCycle G) : Pseudoforest G := by
  intro x
  exact cycle_comap G _ Subtype.val_injective hp

theorem induction_pseudo (hp : Pseudoforest G)
    (P : ∀ (T : Type) [Fintype T], SimpleGraph T → Prop)
    (base : ∀ (T : Type) [Fintype T] (H : SimpleGraph T), SingleCycle H → P T H)
    (step : ∀ (T : Type) [Fintype T] (H : SimpleGraph T) (B C : Finset T),
      Split H B C → P ↥B (blockGraph H B) → P ↥C (blockGraph H C) → P T H) : P V G := by
  suffices ∀ n : ℕ, ∀ (T : Type) [Fintype T] (H : SimpleGraph T),
      Pseudoforest H → Fintype.card T ≤ n → P T H from this _ V G hp le_rfl
  intro n
  induction n with
  | zero =>
    intro T hT H _ hn
    haveI := Fintype.card_eq_zero_iff.mp (Nat.eq_zero_of_le_zero hn)
    exact base _ H (.inl (by intro i; exact isEmptyElim i))
  | succ n ih =>
    intro T hT H hH hn
    cases isEmpty_or_nonempty T with
    | inl ht => exact base _ H (.inl (by intro i; exact isEmptyElim i))
    | inr ht =>
      obtain ⟨x⟩ := ht
      let B := univ.filter (H.Reachable x)
      let C := univ \ B
      have hb : x ∈ B := mem_filter.mpr ⟨mem_univ _,Reachable.refl _⟩
      have hs : Split H B C := by
        refine ⟨disjoint_sdiff_self_right,union_sdiff_of_subset (subset_univ _),?_⟩
        intro i hi j hj ha
        exact (mem_sdiff.mp hj).2 (mem_filter.mpr ⟨mem_univ _,
          (mem_filter.mp hi).2.trans ha.reachable⟩)
      have hc : Fintype.card ↥C ≤ n := by
        rw [Fintype.card_coe]
        have hh : C ⊂ univ := ⟨subset_univ _,fun h => (mem_sdiff.mp (h (mem_univ x))).2 hb⟩
        have hm := card_lt_card hh
        rw [card_univ] at hm
        omega
      let b (i : ↥B) : {y // H.Reachable x y} := ⟨i.val,(mem_filter.mp i.property).2⟩
      have hh : SingleCycle (blockGraph H B) := cycle_comap _ b
        (fun i j h => Subtype.ext (congrArg (fun k : {y // H.Reachable x y} => k.val) h)) (hH x)
      exact step T H B C hs (base _ _ hh)
        (ih _ _ (pseudo_comap H hH Subtype.val Subtype.val_injective) hc)
end
end Transition.Green
#print axioms Transition.Green.induction_pseudo