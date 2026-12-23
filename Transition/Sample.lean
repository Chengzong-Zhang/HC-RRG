import P8Hardcore.Model
import Mathlib.Algebra.Group.Fin.Basic
namespace Transition
open P8Hardcore
noncomputable section
open Classical
variable {d n : ℕ}

/-- Pair offsets a and n-a. For odd degree use the antipode once. -/
def jumpVal (n d i : ℕ) :=
  if 2*i+1 < d then i+1 else if d < 2*i+1 then n-(d-i) else n/2

theorem jump_bounds (hd : d < n) (i : Fin d) :
    0 < jumpVal n d i ∧ jumpVal n d i < n := by
  unfold jumpVal
  split_ifs <;> omega

def jump (hd : d < n) (i : Fin d) : Fin n :=
  ⟨jumpVal n d i,(jump_bounds hd i).2⟩

theorem jump_inj (hd : d < n) : Function.Injective (jump hd) := by
  intro i j h
  have he : jumpVal n d i = jumpVal n d j := congrArg Fin.val h
  apply Fin.ext
  unfold jumpVal at he
  split_ifs at he <;> omega

theorem jump_pair (hd : d < n) (he : Even (n*d)) (i : Fin d) :
    ∃ j : Fin d, jumpVal n d i + jumpVal n d j = n := by
  have hp : Even n ∨ Even d := Nat.even_mul.mp he
  refine ⟨⟨d-1-i.val, by omega⟩, ?_⟩
  simp only [jumpVal]
  rcases hp with ⟨k,hk⟩|⟨k,hk⟩ <;> split_ifs <;> omega

theorem regular_sample (hd : d < n) (he : Even (n*d)) : Nonempty (RegularGraph d n) := by
  letI : NeZero n := ⟨by omega⟩
  let g : Graph n := {
    Adj := fun x y => ∃ i, x + jump hd i = y
    symm := by
      rintro x y ⟨i,rfl⟩
      obtain ⟨j,hj⟩ := jump_pair hd he i
      have hh : jump hd i + jump hd j = 0 := by
        apply Fin.ext
        change (jumpVal n d i + jumpVal n d j) % n = 0
        rw [hj, Nat.mod_self]
      exact ⟨j, by rw [add_assoc,hh,add_zero]⟩
    loopless := by
      rintro x ⟨i,hi⟩
      have h0 : jump hd i = 0 := add_left_cancel (hi.trans (add_zero x).symm)
      exact (jump_bounds hd i).1.ne' (congrArg Fin.val h0) }
  refine ⟨⟨g,fun x => ?_⟩⟩
  let f := fun i => x + jump hd i
  have hf : Function.Injective f := fun _ _ h => jump_inj hd (add_left_cancel h)
  have heq : g.neighborSet x = f '' Set.univ := by
    rw [Set.image_univ]
    rfl
  rw [heq,Set.ncard_image_of_injective _ hf,Set.ncard_univ]
  simp

theorem admissible_unbounded (d M : ℕ) :
    ∃ n ≥ M, Even (n*d) ∧ Nonempty (RegularGraph d n) := by
  let n := (M+d+1)+(M+d+1)
  have he : Even n := ⟨M+d+1,rfl⟩
  exact ⟨n,by unfold n; omega,he.mul_right d,regular_sample (by unfold n; omega) (he.mul_right d)⟩
end
end Transition
