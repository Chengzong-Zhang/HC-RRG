import Transition.BranchOverlapKL
import Transition.BranchOverlapLaw
namespace Transition.Relaxed.Endpoint
noncomputable section
open Real Finset Classical
set_option maxHeartbeats 2400000
variable {p t : ℝ} {R : Pair → ℝ}

def hBit (p : ℝ) (i : Bool) := ((if i then (1:ℝ) else 0)-p)/(p*(1-p))

def ratio (p t : ℝ) (i : Color) := joint p t i / product (bit p) i

def weight (p t : ℝ) (x : Pair) := ratio p t x.1 * ratio p t x.2

theorem ratio_eq (hp : 0 < p) (hu : p < 1/2) (t : ℝ) (i : Color) :
    ratio p t i = 1 + (t-p^2)*hBit p i.1*hBit p i.2 := by
  have hq : 0 < 1-p := by linarith
  rcases i with ⟨a,b⟩
  cases a <;> cases b <;> simp [ratio,hBit,joint,product,bit] <;> field_simp <;> ring

theorem bit_moments (hp : 0 < p) (hu : p < 1/2) :
    avg (joint p 0) (fun c => hBit p c.1) = 0 ∧
    avg (joint p 0) (fun c => hBit p c.2) = 0 ∧
    avg (joint p 0) (fun c => hBit p c.1 * hBit p c.2) = -1/(1-p)^2 := by
  have hq : 0 < 1-p := by linarith
  refine ⟨?_,?_,?_⟩ <;>
    simp [avg,Fintype.sum_prod_type,Fintype.sum_bool,hBit,joint] <;> field_simp <;> ring

theorem weight_sum (hp : 0 < p) (hu : p < 1/2) (t : ℝ) :
    ∑ a, base p a * weight p t a = 1 + (t-p^2)^2/(1-p)^4 := by
  have hq : 0 < 1-p := by linarith
  simp [base,weight,ratio,Fintype.sum_prod_type,Fintype.sum_bool,
    joint,bit,product,edge₁,edge₂]
  field_simp
  ring

theorem joint_kl (hp : 0 < p) (hu : p < 1/2) (t : ℝ) :
    kl (joint p t) (product (bit p)) = overlapCost p t := by
  rw [overlapCost_eq_KL hp (by linarith)]
  simp [kl,avg,Fintype.sum_prod_type,Fintype.sum_bool,joint,product,bit]
  <;> ring

theorem weight_avg (hp : 0 < p) (hu : p < 1/2) (hR : Feasible p t R) :
    avg R (fun x => Real.log (weight p t x)) = 2 * overlapCost p t := by
  have hd (c : Color) : 0 < product (bit p) c := by
    unfold product bit
    have hq : 0 < 1-p := by linarith
    split_ifs <;> positivity
  have hh : avg R (fun x => Real.log (weight p t x)) =
      avg R (fun x => Real.log (ratio p t x.1)) + avg R (fun x => Real.log (ratio p t x.2)) := by
    unfold avg
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro a _
    rcases (hR.nonneg a).eq_or_lt with ha|ha
    · simp [← ha]
    have h : 0 < ratio p t a.1 := div_pos (projected_pos hR.nonneg hR.row ha) (hd _)
    have h' : 0 < ratio p t a.2 := div_pos (projected_pos hR.nonneg hR.col ha) (hd _)
    dsimp only
    rw [weight,Real.log_mul h.ne' h'.ne',mul_add]
  rw [hh,hR.row (fun c => Real.log (ratio p t c)),hR.col (fun c => Real.log (ratio p t c)),
    ← joint_kl hp hu, two_mul]
  rfl

theorem kl_bound (hp : 0 < p) (hu : p < 1/2) (ht : 0 ≤ t) (ht' : t ≤ p)
    (hR : Feasible p t R) :
    2 * overlapCost p t - Real.log (1+(t-p^2)^2/(1-p)^4) ≤ kl R (base p) := by
  have hq : 0 < 1-p := by linarith
  have hd (c : Color) : 0 < product (bit p) c := by
    unfold product bit
    split_ifs <;> positivity
  have h1 : ∑ a, R a = 1 := by
    have he := hR.row (fun _ => 1)
    have hf : avg (joint p t) (fun _ => 1) = 1 := by
      simp [avg,Fintype.sum_prod_type,Fintype.sum_bool,joint]
      <;> ring
    simpa [avg] using he.trans hf
  have hb := joint_nonneg hp hu (t:=0) le_rfl hp.le
  have hw (c) : 0 ≤ ratio p t c :=
    div_nonneg (joint_nonneg hp hu ht ht' c) (hd c).le
  rw [← weight_avg hp hu hR]
  refine kl_transform hR.nonneg h1 (fun a => mul_nonneg (hb _) (hb _))
    (fun a => mul_nonneg (hw _) (hw _)) ?_ (weight_sum hp hu t) (by positivity)
  intro a ha
  exact ⟨mul_pos (projected_pos hR.nonneg hR.first ha) (projected_pos hR.nonneg hR.second ha),
    mul_pos (div_pos (projected_pos hR.nonneg hR.row ha) (hd _))
      (div_pos (projected_pos hR.nonneg hR.col ha) (hd _))⟩

theorem exponent_bound (d : ℕ) (hp : 0 < p) (hu : p < 1/2) (ht : 0 ≤ t) (ht' : t ≤ p)
    (hR : Feasible p t R) :
    -overlapCost p t + d/2 * (2*overlapCost p t - kl R (base p)) ≤
    -overlapCost p t + d*(t-p^2)^2/(2*(1-p)^4) := by
  have hq : 0 < 1-p := by linarith
  have hh := kl_bound hp hu ht ht' hR
  have h := Real.log_le_sub_one_of_pos (by positivity : 0 < 1+(t-p^2)^2/(1-p)^4)
  rw [show d*(t-p^2)^2/(2*(1-p)^4) = d/2 * ((t-p^2)^2/(1-p)^4) by rw [div_mul_div_comm]]
  apply add_le_add le_rfl
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  linarith only [hh,h]

end
end Transition.Relaxed.Endpoint
#print axioms Transition.Relaxed.Endpoint.exponent_bound
#print axioms Transition.Relaxed.Endpoint.ratio_eq
#print axioms Transition.Relaxed.Endpoint.bit_moments



