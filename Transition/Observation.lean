import Transition.Inputs
namespace Transition
open Finset
noncomputable section
open Classical
variable {n d : ℕ} (S B : Finset (Fin n))

/-- For σ = true record the partner of every stub in B.
For σ = false retain just the pairs from S into B.
Each pair is written with its B-end second. -/
abbrev Record (n d : ℕ) := Finset (Stub n d × Stub n d)
def observe (σ : Bool) (p : Pairing n d) : Record n d :=
  univ.filter fun xy => xy.2.1 ∈ B ∧ (σ = true ∨ xy.1.1 ∈ S) ∧ p.val xy.1 = xy.2
def residual (e : Record n d) :=
  S.filter fun v => ∀ k : Fin d, ∀ y : Stub n d, ((v,k),y) ∉ e
def untouched (e : Record n d) :=
  univ.filter fun v : Fin n => v ∉ B ∧ ∀ k : Fin d, ∀ y : Stub n d, ((v,k),y) ∉ e
def remaining (p : Pairing n d) :=
  S.filter fun v => ∀ k : Fin d, (p.val (v,k)).1 ∉ B

theorem residual_eq (σ : Bool) (p : Pairing n d) :
    residual S (observe S B σ p) = remaining S B p := by
  ext v
  simp only [residual,remaining,mem_filter]
  refine and_congr_right fun hv => ?_
  constructor
  · intro h k hB
    exact h k (p.val (v,k)) (mem_filter.mpr ⟨mem_univ _,hB,Or.inr hv,rfl⟩)
  · intro h k y hy
    obtain ⟨_,hb,_,he⟩ := mem_filter.mp hy
    exact h k (by rw [show p.val (v,k) = y from he]; exact hb)

theorem untouched_eq (p : Pairing n d) :
    untouched B (observe S B true p) =
      (univ.filter fun v : Fin n => v ∉ B ∧ ∀ k : Fin d, (p.val (v,k)).1 ∉ B) := by
  ext v
  simp only [untouched,mem_filter, mem_univ,true_and]
  refine and_congr_right fun _ => ?_
  constructor
  · intro h k hB
    exact h k (p.val (v,k)) (mem_filter.mpr ⟨mem_univ _,hB,Or.inl rfl,rfl⟩)
  · intro h k y hy
    obtain ⟨_,hb,_,he⟩ := mem_filter.mp hy
    exact h k (by rw [show p.val (v,k) = y from he]; exact hb)

theorem exposes_B (p : Pairing n d) (y : Stub n d) (hy : y.1 ∈ B) (x : Stub n d) :
    (x,y) ∈ observe S B true p ↔ p.val y = x := by
  simp only [observe,mem_filter,mem_univ,true_and,hy,true_or]
  exact ⟨fun h => by rw [← h, p.property.1 x],fun h => by rw [← h,p.property.1 y]⟩

theorem weight_before_sampling (σ : Bool) (p q : Pairing n d)
    (he : observe S B σ p = observe S B σ q) (w : ℝ) :
    (1+w)^(remaining S B p).card = (1+w)^(remaining S B q).card := by
  rw [← residual_eq S B σ p,← residual_eq S B σ q,he]
end
end Transition
