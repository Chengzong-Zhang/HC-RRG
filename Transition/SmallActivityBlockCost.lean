import Transition.SmallActivityDeath
import Transition.SmallActivitySupport
namespace Transition.Local
open P8Hardcore Finset
noncomputable section
open Classical
set_option maxHeartbeats 700000
variable {V : Type} [Fintype V] (H : SimpleGraph V) (v : V → ℝ)

theorem raw_death (i : V) (f : State H → ℝ) :
    raw H v (deathAt H f i) = raw H v (fun X =>
      if h : Available H X i then v i * (f (insertState H X i h)-f X)^2 else 0) := by
  rw [raw_site H v i,raw_site H v i]
  apply sum_congr rfl
  intro X hx
  have hi := (mem_filter.mp hx).2
  by_cases h : Available H X i
  · have hh : ¬ Available H (insertState H X i h) i := fun h' => h'.1 (mem_insert_self _ _)
    simp [deathAt,h,hh,eraseState_of_absent H i X hi,eraseState_insert]
  · simp [deathAt,h,eraseState_of_absent H i X hi]

theorem death_eq (hv : ∀ i, 0 < v i) (f : State H → ℝ) :
    (∑ i, mean (hardCore H v) (deathAt H f i)) = birthEnergy H v f := by
  apply mul_left_cancel₀ (partition_pos H v (fun k => (hv k).le)).ne'
  rw [mul_sum]
  simp only [← raw_eq H v hv,raw_death]
  simp only [raw,birthEnergy,hardCore,mul_sum,← mul_assoc,
    mul_div_cancel₀ _ (partition_pos H v (fun k => (hv k).le)).ne']
  rw [sum_comm]

variable {n : ℕ} (G : Graph n) (u : Fin n → ℝ) (f : State G → ℝ)

def siteCost (i : Fin n) := mean (hardCore G u) (deathAt G f i)

theorem sum_siteCost (hu : ∀ i, 0 < u i) :
    ∑ i, siteCost G u f i = birthEnergy G u f := by
  refine Eq.trans ?_ (death_eq G u hu f)
  apply sum_congr rfl
  intro i _
  exact congrArg (fun S => @mean _ S (hardCore G u) (deathAt G f i)) (Small.stateFintype_eq G)

theorem siteCost_nonneg (hu : ∀ i, 0 < u i) (i : Fin n) : 0 ≤ siteCost G u f i := by
  unfold siteCost mean
  apply sum_nonneg
  intro X _
  exact mul_nonneg (hardCore_pos G u hu X).le (sq_nonneg _)

theorem block_cost {a q : ℝ} (ha : 0 < a) (ha' : a ≤ 1)
    (hq : 0 < q) (hq' : q ≤ a/(1+1.05)) (hu : ∀ i, a ≤ u i ∧ u i ≤ 1.05)
    (B : Finset (Fin n)) :
    blockLoss G (hardCore G u) f B ≤
      componentCost q B.card * ∑ i ∈ B, siteCost G u f i := by
  let μ := hardCore G u
  let K := fiberK G μ B
  have hp (i) := ha.trans_le (hu i).1
  have hμ (X) : 0 < μ X := hardCore_pos G u hp X
  have hk := fiber_kernel G μ B hμ
  have he : (∑ i ∈ B, siteCost G u f i) = mean μ (step K (death G B f)) := by
    rw [mean_step hk (fiber_reversible G μ B)]
    simp only [siteCost,mean,death,mul_sum]
    rw [sum_comm]
  rw [fiber_loss G μ B hμ,he,mean,mean,mul_sum]
  refine sum_le_sum fun X _ => ?_
  rw [mul_left_comm (componentCost _ _)]
  apply mul_le_mul_of_nonneg_left _ (hμ X).le
  have hm : IsProbability (K X) := ⟨hk.1 X,hk.2 X⟩
  have hδ := pow_pos hq B.card
  have hb := fiber_floor G B X u ha ha' hq hq' hu
  refine (entropy_sq_support hm hδ hb f).trans
    ((mul_le_mul_of_nonneg_left (fiber_path G B X μ hμ hδ hb f)
      (by positivity : 0 ≤ 4/q^B.card)).trans_eq ?_)
  change 4/q^B.card * (↑B.card / q^B.card * mean (K X) (death G B f)) =
    componentCost q B.card * mean (K X) (death G B f)
  unfold componentCost
  ring

end
end Transition.Local
#print axioms Transition.Local.block_cost
