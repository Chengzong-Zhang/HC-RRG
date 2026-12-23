import Transition.Inputs
import P8Hardcore.Clock

namespace Transition.Empirical
open P8Hardcore Finset
noncomputable section
open Classical

variable {V : Type*} [Fintype V] (G : SimpleGraph V)
variable (u : V → ℝ) (hu : ∀ i, 0 < u i) (ν : State G → ℝ)
include hu

theorem site_density_fixed (i : V) (hν : evolve (siteKernel G u i) ν = ν) (X : State G) :
    step (siteKernel G u i) (fun Y => ν Y / hardCore G u Y) X = ν X / hardCore G u X := by
  have hpos (Y : State G) := (hardCore_pos G u hu Y).ne'
  apply (eq_div_iff (hpos X)).mpr
  unfold step
  rw [sum_mul, ← congrFun hν X]
  unfold evolve
  refine sum_congr rfl fun Y _ => ?_
  calc
    _ = (hardCore G u X * siteKernel G u i X Y) * (ν Y / hardCore G u Y) := by ring
    _ = _ := by
      rw [siteKernel_balance, ← mul_div_assoc,
        show hardCore G u Y * siteKernel G u i Y X * ν Y =
          (ν Y * siteKernel G u i Y X) * hardCore G u Y by ring,
        mul_div_cancel_right₀ _ (hpos Y)]

theorem site_density_same (i : V) (hν : evolve (siteKernel G u i) ν = ν)
    (X Y : State G) (hXY : eraseState G X i = eraseState G Y i) :
    ν X / hardCore G u X = ν Y / hardCore G u Y := by
  rw [← site_density_fixed G u hu ν i hν X, ← site_density_fixed G u hu ν i hν Y,
    site_step_eq, site_step_eq]
  have hf : siteFiber G i X = siteFiber G i Y := by simp [siteFiber,hXY]
  rw [hf]

/-- Single-site stationarity on a finite block fixes the density on each
exterior fiber. This uses legal deletion paths inside the block. -/
theorem density_constant_on_exterior (B : Finset V)
    (hν : ∀ i ∈ B, evolve (siteKernel G u i) ν = ν)
    (X Y : State G) (hXY : X.val \ B = Y.val \ B) :
    ν X / hardCore G u X = ν Y / hardCore G u Y := by
  induction B using Finset.induction_on generalizing X Y with
  | empty =>
    simp only [sdiff_empty] at hXY
    rw [Subtype.ext hXY]
  | @insert i B hi hrec =>
    let X' := eraseState G X i
    let Y' := eraseState G Y i
    have hs := hν i (mem_insert_self _ _)
    have hx := site_density_same G u hu ν i hs X X' (eraseState_idem G i X).symm
    have hy := site_density_same G u hu ν i hs Y Y' (eraseState_idem G i Y).symm
    rw [hx,hy]
    apply hrec (fun v hv => hν v (mem_insert_of_mem hv))
    ext v
    have hh := congrArg (fun s : Finset V => v ∈ s) hXY
    have norm (Z : State G) : v ∈ Z.val \ insert i B ↔
        v ∈ (eraseState G Z i).val \ B := by
      simp [eraseState, and_assoc, and_left_comm]
    exact (norm X).symm.trans (Iff.of_eq hh) |>.trans (norm Y)

/-- The conditional weights on an exterior fiber are exactly the Gibbs
weights, including for blocks that have an arbitrary fixed exterior. -/
theorem finite_block_DLR (B : Finset V)
    (hν : ∀ i ∈ B, evolve (siteKernel G u i) ν = ν)
    (X Y : State G) (hXY : X.val \ B = Y.val \ B) :
    let F := univ.filter (fun Z : State G => Z.val \ B = Y.val \ B)
    ν X = (∑ Z ∈ F, ν Z) / (∑ Z ∈ F, hardCore G u Z) * hardCore G u X := by
  intro F
  let c := ν Y / hardCore G u Y
  have he (Z : State G) (hZ : Z.val \ B = Y.val \ B) : ν Z = c*hardCore G u Z :=
    (div_eq_iff (hardCore_pos G u hu Z).ne').mp
      (density_constant_on_exterior G u hu ν B hν Z Y hZ)
  have hpos : 0 < ∑ Z ∈ F, hardCore G u Z := (hardCore_pos G u hu Y).trans_le
    (single_le_sum (fun Z _ => (hardCore_pos G u hu Z).le) (mem_filter.mpr ⟨mem_univ _,rfl⟩))
  have hsum : ∑ Z ∈ F, ν Z = c * ∑ Z ∈ F, hardCore G u Z := by
    rw [mul_sum]
    exact sum_congr rfl fun Z hZ => he Z (mem_filter.mp hZ).2
  rw [hsum, mul_div_cancel_right₀ _ hpos.ne']
  exact he X hXY

end
end Transition.Empirical

#print axioms Transition.Empirical.finite_block_DLR
