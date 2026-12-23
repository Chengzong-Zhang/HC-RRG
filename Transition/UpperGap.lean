import Transition.Clock
import Transition.Cut
namespace Transition
open P8Hardcore Finset
noncomputable section
open Classical

section
variable {V : Type} [Fintype V] (G : SimpleGraph V) {z : ℝ}

theorem one_site_variance (hz : 0 < z) (v : V) (f : State G → ℝ) :
    dirichlet (hardCore G (fun _ => z)) (siteKernel G (fun _ => z) v) f ≤ variance (hardCore G (fun _ => z)) f := by
  let K := siteKernel G (fun _ => z) v
  let m := mean (hardCore G (fun _ => z)) f
  let g := fun X => 2*m - step K f X
  have orth : mean (hardCore G (fun _ => z)) (fun X => g X * (f X - step K f X)) = 0 := by
    unfold K
    refine (site_birth_bilinear G (fun _ => z) (fun _ => hz) v g f).trans ?_
    rw [Finset.sum_eq_zero, zero_div]
    intro X _
    by_cases ha : Available G X v
    · have hf : siteFiber G v (insertState G X v ha) = siteFiber G v X := by
        simp [siteFiber,eraseState_insert,eraseState_of_absent G v X ha.1]
      have hg : g (insertState G X v ha) = g X := by simp [g,K,site_step_eq,hf]
      simp [ha,hg]
    · simp [ha]
  calc
    _ ≤ variance (hardCore G (fun _ => z)) f + mean (hardCore G (fun _ => z)) (fun X => g X * (f X - step K f X)) := by
      change (∑ X, hardCore G (fun _ => z) X * (f X * (f X - step K f X))) ≤
        (∑ X, hardCore G (fun _ => z) X * (f X - m)^2) + ∑ X, hardCore G (fun _ => z) X * (g X * (f X - step K f X))
      rw [← sum_add_distrib]
      refine sum_le_sum fun X _ => ?_
      rw [← mul_add]
      apply mul_le_mul_of_nonneg_left _ (hardCore_pos G _ (fun _ => hz) X).le
      dsimp only [g]
      nlinarith [sq_nonneg (m - step K f X)]
    _ = _ := by rw [orth,add_zero]

def bit (v : V) (X : State G) : ℝ := if v ∈ X.val then 1 else 0

theorem bit_energy [Nonempty V] (hz : 0 < z) (v : V) :
    dirichlet (hardCore G (fun _ => z)) (heatBath G z) (bit G v) =
      dirichlet (hardCore G (fun _ => z)) (siteKernel G (fun _ => z) v) (bit G v) / Fintype.card V := by

  refine (dirichlet_heatBath G z hz (bit G v)).trans ?_
  conv_rhs =>
    rw [dirichlet,site_birth_bilinear G _ (fun _ => hz),div_div,mul_comm (1+z)]
  unfold birthEnergy
  congr 1
  apply sum_congr rfl
  intro X _
  congr 1
  rw [sum_eq_single v]
  · simp [pow_two]
  · intro i _ h
    have hb (ha : Available G X i) : bit G v (insertState G X i ha) = bit G v X := by
      simp [bit,insertState,Ne.symm h]
    split
    · next ha => rw [hb ha]; ring
    · rfl
  · simp

end

def GapUpper : Prop := ∀ (V : Type) [Fintype V] [Nonempty V] (G : SimpleGraph V),
  ∀ z : ℝ, 0 < z →
    spectralGap (hardCore G (fun _ => z)) (heatBath G z) ≤ 1 / Fintype.card V

theorem gap_upper_general {V : Type} [Fintype V] [Nonempty V] (G : SimpleGraph V)
    {z : ℝ} (hz : 0 < z) (v : V) :
    spectralGap (hardCore G (fun _ => z)) (heatBath G z) ≤ 1/Fintype.card V := by
  let X : State G := ⟨{v}, by simp [SimpleGraph.isIndepSet_iff]⟩
  have hv := variance_pos_of_ne (μ := hardCore G (fun _ => z)) (hardCore_pos G _ (fun _ => hz))
    (bit G v) (x := X) (y := emptyState G) (by simp [bit,X,emptyState])
  obtain ⟨hp,hk,_,hs⟩ := thermal G hz
  unfold spectralGap
  refine le_trans (csInf_le ?_ ⟨bit G v,hv,rfl⟩) ?_
  · refine ⟨0,?_⟩
    rintro _ ⟨f,hf,rfl⟩
    exact div_nonneg (energy_nonneg hp hk hs f) hf.le
  · apply (div_le_iff₀ hv).mpr
    refine (bit_energy G hz v).le.trans ?_
    rw [div_mul_eq_mul_div,one_mul]
    exact div_le_div_of_nonneg_right (one_site_variance G hz v _) (Nat.cast_nonneg _)

/-- Upper half of the gap statement of 1.2. No event or activity restriction. -/
theorem gap_upper : GapUpper := by
  intro V _ h G z hz
  exact gap_upper_general G hz (Classical.choice h)

end
end Transition
