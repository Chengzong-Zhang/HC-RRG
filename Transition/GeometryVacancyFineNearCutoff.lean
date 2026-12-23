import Transition.SmallActivityTiny
import Transition.GeometryVacancyFineNearPair
import Transition.GeometryVacancyFineNearEigen
import Transition.GeometryVacancyFineNearComm
namespace Transition.Field.Fine.Refined
noncomputable section
open Real P8Hardcore Finset Classical Filter Vacancy Band MeasureTheory Empirical Local Amp
open scoped Topology
attribute [local instance high] Small.stateFintype
set_option maxHeartbeats 1600000
variable {m d : ℕ} {x ε : ℝ} (F : Graph m)


def ramp (x : ℝ) := min 1 (max 0 x)

def cutoff (d : ℕ) (X : State F) := ramp (2*(L d + 0.75 - fraction d X))

theorem cutoff_lip (d : ℕ) (X : State F) (i : Fin m) :
    |birthGradient F (cutoff F d) i X| ≤ 2*(d:ℝ)/m := by
  rw [birthGradient]
  split
  next h =>
    have hf : fraction d (insertState F X i h) = fraction d X + (d:ℝ)/m := by
      have hc : (insertState F X i h).val.card = X.val.card + 1 := Small.insert_card F X i h
      simp only [fraction,hc,Nat.cast_add,Nat.cast_one]
      ring
    unfold cutoff ramp
    rw [hf]
    have hp : 0 ≤ (d:ℝ)/m := by positivity
    rw [mul_div_assoc,abs_le]
    constructor <;> simp only [min_def,max_def] <;> split_ifs <;> linarith
  rw [abs_zero]
  positivity

theorem cutoff_energy (d : ℕ) (f : State F → ℝ)
    (hγ : 0 < (m:ℝ)*(1+exp x)*gap F (exp x)) :
    weight F x (gradientEnvelope F x f) (fun X => fraction d X < L d+0.25) *
      ((m:ℝ)*(1+exp x)*gap F (exp x)) ≤
      E F (fun _ => exp x) (times F (cutoff F d) (birthGradient F f)) := by
  rw [state_E]
  unfold weight
  simp_rw [Small.stateFintype_eq]
  unfold mean
  rw [sum_mul]
  apply sum_le_sum
  intro X _
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (hardCore_pos _ _ (fun _ => exp_pos _) X).le
  dsimp only
  split
  next h =>
    have hc : cutoff F d X = 1 := min_eq_left (le_max_of_le_right (by linarith only [h]))
    rw [gradientEnvelope,div_pow,sq_sqrt hγ.le,div_mul_cancel₀ _ hγ.ne',
      Angle.rad_sq _ _ _ (fun _ => exp_pos _)]
    simp only [Q,Amp.mass,times,hc,one_mul,le_refl]
  rw [zero_mul]
  exact sum_nonneg (fun i _ => mass_nonneg _ _ _ _ (fun _ => exp_pos _) i)

theorem cutoff_K (hd : DegreeLE F d) (hx : exp x ≤ 1.05)
    (f : State F → ℝ) {γ : ℝ} (he : ∀ X, negativeGenerator F (fun _ => exp x) f X = γ*f X)
    (hn : normSq (Transition.law F (exp x)) f = 1)
    (hE : birthEnergy F (fun _ => exp x) f = γ) (hp : 0 < γ) (hs : γ ≤ 1) :
    let k := times F (cutoff F d) (birthGradient F f)
    Local.K F (fun _ => exp x) k ≤ γ*E F (fun _ => exp x) k +
      (2*(d:ℝ)/m)^2*(3*m+1.05*d)*γ := by
  let u := fun _ : Fin m => exp x
  let g := birthGradient F f
  have hu (i) : 0 < u i := exp_pos x
  have hu' (i) : u i ≤ 1.05 := hx
  have hK : Local.K F u g = γ^2 := by
    rw [show g = birthGradient F f from rfl,Bridge.K_gradient F u hu,LowGradient.lap_eq F u hu]
    calc
      _ = γ^2 * normSq (Transition.law F (exp x)) f := by
        unfold normSq
        unfold mean
        rw [mul_sum]
        apply sum_congr rfl
        intro X _
        dsimp only
        unfold u Transition.law
        rw [he]
        ring
      _ = _ := by rw [hn,mul_one]
  have ht := lower_bound F u g hd hu hu'
  have hg : E F u g = γ := (E_gradient F u f).trans hE
  rw [hK,hg] at ht
  have hh : Local.H F u g ≤ 1.05*d*γ := by linarith only [ht,mul_le_mul_of_nonneg_left hs hp.le]
  have hc := LowGradient.comm_bound F u hu hu' (cutoff F d) g (cutoff_lip F d)
  rw [Fintype.card_fin,hg] at hc
  have hloc := localization F u g (cutoff F d)
  rw [show fieldSum F u (polar F u g (times F (fun X => (cutoff F d X)^2) g)) =
    γ*E F u (times F (cutoff F d) g) from LowGradient.eigen_local F u hu (cutoff F d) f he] at hloc
  intro k
  change Local.K F u (times F (cutoff F d) g) ≤ γ * E F u (times F (cutoff F d) g) + _
  rw [add_comm,← sub_le_iff_le_add,Local.K,hloc]
  refine hc.trans ?_
  rw [mul_assoc _ (3*(m:ℝ)+1.05*d) γ,add_mul]
  exact mul_le_mul_of_nonneg_left (add_le_add le_rfl hh) (sq_nonneg _)

end
end Transition.Field.Fine.Refined

#print axioms Transition.Field.Fine.Refined.cutoff_K
#print axioms Transition.Field.Fine.Refined.cutoff_energy
