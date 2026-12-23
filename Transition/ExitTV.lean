import Transition.Cut
import Transition.ExitBound
namespace Transition.ExitPath
open P8Hardcore Finset
noncomputable section
open Classical
variable {A : Type} [Fintype A] {P : A → A → ℝ} {μ : A → ℝ}

theorem terminal (f : A → ℝ) (t : ℕ) (x : A) :
    pay P t x (fun w => f (w (Fin.last t))) = mean ((evolve P)^[t] (pointMass x)) f := by
  rw [point_duality]
  induction t generalizing x with
  | zero => rfl
  | succ t ih =>
    rw [pay,Function.iterate_succ_apply']
    rw [show Fin.last (t+1) = (Fin.last t).succ by rfl]
    simp only [Fin.cons_succ,ih,step]

theorem tv_lower (hp : IsKernel P) (hμ : IsProbability μ)
    (E : A → Prop) (t : ℕ) (x : A) :
    1 - mass μ E - leave P E t x ≤ totalVariation ((evolve P)^[t] (pointMass x)) μ := by
  let f (y : A) : ℝ := if E y then 0 else 1
  have hf (y : A) : f y = 0 ∨ f y = 1 := by unfold f; split <;> simp
  have hq : IsProbability ((evolve P)^[t] (pointMass x)) := by
    induction t with
    | zero => exact probability_pointMass _
    | succ t ih => rw [Function.iterate_succ_apply']; exact evolve_probability hp ih
  have hu : mean ((evolve P)^[t] (pointMass x)) f ≤ leave P E t x := by
    rw [← terminal]
    refine pay_le hp (fun _ => True) (fun _ _ _ _ => trivial) t x trivial _ _ ?_
    intro w _
    unfold f
    split
    · split <;> norm_num
    · next h => rw [if_pos (show ∃ i, ¬ E (w i) from ⟨_,h⟩)]
  have hm : mean μ f = 1 - mass μ E := by
    rw [← hμ.2,mass,← sum_sub_distrib]
    refine sum_congr rfl fun y _ => ?_
    by_cases h : E y <;> simp [f,h]
  have hobs := obs_tv hq hμ hf
  have hsym : totalVariation μ ((evolve P)^[t] (pointMass x)) =
      totalVariation ((evolve P)^[t] (pointMass x)) μ := by
    unfold totalVariation
    simp only [abs_sub_comm (μ _)]
  rw [hsym,hm] at hobs
  linarith
end
end Transition.ExitPath
