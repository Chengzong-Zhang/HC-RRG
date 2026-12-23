import Transition.SmallActivityReveal
import Transition.SmallActivityFiber
namespace Transition.Local
open P8Hardcore Finset Real Filter
open scoped Sym2
noncomputable section
open Classical
set_option maxHeartbeats 650000
variable {n : ℕ} {c : ℝ}

def FiberReveal (G : Graph n) (μ : State G → ℝ) (c : ℝ) : Prop :=
  ∀ (B : Finset (Fin n)) (X : State G) (f : State G → ℝ),
    (∑ i ∈ B, phiEnt (fiberK G μ B X) (condSq G μ f (B.erase i))) ≤
      c * phiEnt (fiberK G μ B X) (fun Y => (f Y)^2)

theorem reveal_fibers (G : Graph n) (μ : State G → ℝ) (hμ : ∀ X, 0 < μ X)
    (hh : FiberReveal G μ c) (f : State G → ℝ) : Reveal G μ f c := by
  intro B
  have he (i) := fiber_loss_sub G μ B hμ (erase_subset i B) f
  simp only [he]
  rw [fiber_loss G μ B hμ f]
  unfold mean
  rw [sum_comm,mul_sum]
  apply sum_le_sum
  intro X _
  rw [← mul_sum,mul_left_comm]
  exact mul_le_mul_of_nonneg_left (hh B X f) (hμ X).le

theorem block_of_fibers
    (h : ∀ d : ℕ, 3 ≤ d → ∀ a : ℝ, 0 < a → a ≤ 1 → ∃ c : ℝ, 0 < c ∧
      ∀ n : ℕ, ∀ G : Graph n, DegreeLE G d →
      (∃ i j, (G.deleteEdges {s(i,j)}).IsAcyclic) →
      ∀ u : Fin n → ℝ, (∀ i, a ≤ u i ∧ u i ≤ 1.05) → FiberReveal G (hardCore G u) c) :
    BlockInput := by
  intro d hd a ha ha' q α hα hα'
  obtain ⟨c,hc,hr⟩ := h d hd a ha ha'
  have hq : 0 < q := lowerQ_pos d ha
  have hq' : q ≤ 1 := (lowerQ_le d ha).trans ((div_le_iff₀ (by norm_num : (0:ℝ) < 1+1.05)).mpr (by linarith))
  have hα1 : α ≤ 1 := by
    have hd' : (3:ℝ) ≤ d := by exact_mod_cast hd
    refine hα'.le.trans ((div_le_iff₀ (by positivity : (0:ℝ) < 4*(d:ℝ)^2)).mpr ?_)
    nlinarith
  refine ⟨exp (2*c/α),exp_pos _,?_⟩
  filter_upwards [(tendsto_natCast_atTop_atTop (R:=ℝ)).eventually
    (eventually_gt_atTop (2*c / α))] with n hn
  intro G hdeg hcyc u hu f
  have hn' : 2*c < α*n := by
    rw [mul_comm α]
    exact (div_lt_iff₀ hα).mp hn
  have hp (i) := ha.trans_le (hu i).1
  have hμ (X) := hardCore_pos G u hp X
  have hh : IsProbability (hardCore G u) := by
    apply (congrArg (fun S => @IsProbability _ S (hardCore G u)) (Small.stateFintype_eq G)).mpr
    exact ⟨fun X => (hμ X).le, hardCore_sum G u fun i => (hp i).le⟩
  exact block_reveal G _ f hh hc hα hα1 hn'
    (reveal_fibers G _ hμ (hr n G hdeg hcyc u hu) f)

end
end Transition.Local
#print axioms Transition.Local.block_of_fibers
