import Transition.SmallActivityBridgeSpinStep
namespace Transition.Table
noncomputable section
open Classical P8Hardcore Finset Filter
open scoped Topology
set_option maxHeartbeats 1000000
variable {V : Type} {B : ℝ}
open Spread Local Band Empirical MeasureTheory
variable {d : ℕ} {n : ℕ → ℕ} {G : ∀ i, Graph (n i)} {v : ℕ → ℝ}
  {g : ∀ i, Field (G i)} {R : ∀ i, State (G i) → ℝ}
  {W : ℕ → Type} [∀ i, Fintype (W i)] {p : ∀ i, W i → ℝ} {π : ∀ i, W i → V → Fin (n i)}
  {N : V → Fin d → V} {o : V} {φ : ℕ → ℕ} {ν : Measure (Record V)} {l : ℝ}

structure Consistent (N : V → Fin d → V) (x : Record V) : Prop where
  lists : ∀ L M, Identical L M x → after L x = after M x
  involution : ∀ L u, shift u (shift u (after L x)) = after L x
  spin : ∀ L u, flag u (shift u (after L x)) = freeIndicator N u (after L x)
  fixed : ∀ L u j, u ≠ j → (shift u (after L x)).1 j [] = (after L x).1 j []
  support : ∀ L u, freeIndicator N u (after L x) * (after L x).2 u [] = (after L x).2 u []

theorem DrawLimit.consistent [Countable V] [IsProbabilityMeasure ν] {T : SimpleGraph V}
    (h : DrawLimit G v g R p π φ ν) (hφ : Tendsto φ atTop atTop)
    (ht : T.Connected) (hN : TreePorts T N) (hπ : ∀ i a, Covers N (G i) (π i a))
    (hu : ∀ i, Uniform (p i) (π i) o)
    (hp : ∀ i, IsProbability (p i)) (hv : ∀ i, 0 < v i)
    (hR : ∀ i, normSq (hardCore (G i) (fun _ => v i)) (R i) = 1)
    (hbad : ∀ k, Tendsto (fun i => badRootFraction (G i) k) atTop (𝓝 0))
    (hg : ∀ i, Legal (G i) (g i)) :
    ∀ᵐ x ∂ν, Consistent N x := by
  have hclosed : ∀ {s : Set (Record V)}, IsClosed s → ∀ k,
      (∀ i X a, goodRoot (G i) k (π i a o) →
        record (G i) (g i) (R i) (π i a) X ∈ s) → ∀ᵐ x ∂ν, x ∈ s :=
    fun hs => h.closed hφ hu hp hv hR hbad hs
  have h₁ : ∀ᵐ x ∂ν, ∀ L M, Identical L M x → after L x = after M x := by
    refine ae_all_iff.mpr fun L => ae_all_iff.mpr fun M => ?_
    exact hclosed (identity_closed L M) 0 fun _ _ _ _ => list_identity _ _ _ _
  have h₂ : ∀ᵐ x ∂ν, ∀ L u, shift u (shift u (after L x)) = after L x := by
    refine ae_all_iff.mpr fun L => ae_all_iff.mpr fun u => ?_
    exact hclosed (isClosed_eq
      ((shift_continuous u).comp ((shift_continuous u).comp (after_continuous L)))
      (after_continuous L)) 0 fun _ _ _ _ => after_twice _ _ _ _
  have h₃ : ∀ᵐ x ∂ν, ∀ L u, flag u (shift u (after L x)) = freeIndicator N u (after L x) := by
    refine ae_all_iff.mpr fun L => ae_all_iff.mpr fun u => ?_
    refine hclosed (isClosed_eq ((flag_continuous u).comp
      ((shift_continuous u).comp (after_continuous L)))
      ((free_continuous N u).comp (after_continuous L))) 0 ?_
    intro i X a _
    change flag u (shift u (after L (record (G i) (g i) (R i) (π i a) X))) =
      freeIndicator N u (after L (record (G i) (g i) (R i) (π i a) X))
    rw [after_record]
    exact flag_record (hπ i a) _ _
  have h₄ : ∀ᵐ x ∂ν, ∀ L u j, u ≠ j → (shift u (after L x)).1 j [] = (after L x).1 j [] := by
    refine ae_all_iff.mpr fun L => ae_all_iff.mpr fun u => ae_all_iff.mpr fun j => ?_
    by_cases he : u = j
    · exact Eventually.of_forall fun _ hh => (hh he).elim
    let a := (ht o u).some
    let b := (ht o j).some
    have hm : IsClosed {x : Record V | (shift u (after L x)).1 j [] = (after L x).1 j []} := by
      apply isClosed_eq <;> simp only [shift,after] <;> fun_prop
    refine (hclosed hm (a.length+b.length) ?_).mono fun x hx _ => hx
    intro i X t hroot
    simp only [Set.mem_setOf_eq,after_record]
    exact preserves_other hN (hπ i t) _ he ⟨a,Nat.le_add_right _ _⟩ ⟨b,Nat.le_add_left _ _⟩ hroot
  have h₅ : ∀ᵐ x ∂ν, ∀ L u,
      freeIndicator N u (after L x) * (after L x).2 u [] = (after L x).2 u [] := by
    refine ae_all_iff.mpr fun L => ae_all_iff.mpr fun u => ?_
    have hc : Continuous (fun x : Record V => (after L x).2 u []) := by unfold after;fun_prop
    refine hclosed (isClosed_eq (((free_continuous N u).comp (after_continuous L)).mul hc) hc) 0 ?_
    intro i X a _
    change freeIndicator N u (after L (record (G i) (g i) (R i) (π i a) X)) *
      (after L (record (G i) (g i) (R i) (π i a) X)).2 u [] =
        (after L (record (G i) (g i) (R i) (π i a) X)).2 u []
    rw [after_record]
    exact support_record (hπ i a) (hg i) _ _
  filter_upwards [h₁,h₂,h₃,h₄,h₅] with x h₁ h₂ h₃ h₄ h₅
  exact ⟨h₁,h₂,h₃,h₄,h₅⟩
end
end Transition.Table
#print axioms Transition.Table.DrawLimit.consistent