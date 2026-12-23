import P8Hardcore.BernoulliSample
import Mathlib.Data.Real.Sqrt
namespace Transition.RandomMark
open P8Hardcore Finset Real
noncomputable section
open Classical
set_option maxHeartbeats 950000
variable {n : ℕ} {θ : ℝ}

def bit (θ x : ℝ) := √θ * |x|
def miss (θ x : ℝ) := √(1-θ*x^2)
def corr (θ x y : ℝ) := bit θ x * bit θ y + miss θ x * miss θ y

theorem bit_sq (h : 0 ≤ θ) (x : ℝ) : bit θ x ^ 2 = θ*x^2 := by
  rw [bit,mul_pow,sq_sqrt h,sq_abs]

theorem miss_sq {x : ℝ} (hx : θ*x^2 ≤ 1/2) : miss θ x ^ 2 = 1-θ*x^2 :=
  sq_sqrt (by linarith)

theorem miss_ge (h : 0 ≤ θ) {x : ℝ} (hx : θ*x^2 ≤ 1/2) : bit θ x ≤ miss θ x := by
  have hm : 0 ≤ miss θ x := sqrt_nonneg _
  exact le_of_sq_le_sq (by rw [bit_sq h,miss_sq hx];linarith) hm

theorem corr_le (h : 0 ≤ θ) {x y : ℝ} (hx : θ*x^2 ≤ 1/2) (hy : θ*y^2 ≤ 1/2) :
    0 ≤ corr θ x y ∧ corr θ x y ≤ 1 ∧ 2*(1-corr θ x y) ≤ 2*θ*(x-y)^2 := by
  let a := bit θ x
  let b := bit θ y
  let c := miss θ x
  let d := miss θ y
  have ha : a^2 = θ*x^2 := bit_sq h _
  have hb : b^2 = θ*y^2 := bit_sq h _
  have hc : c^2 = 1-θ*x^2 := miss_sq hx
  have hd : d^2 = 1-θ*y^2 := miss_sq hy
  have hh : (c-d)^2 ≤ (a-b)^2 := by
    have hp : 0 < c := sqrt_pos.mpr (by linarith)
    have hq : 0 ≤ d := sqrt_nonneg _
    have hp' : 0 < (c+d)^2 := by positivity
    have he : (c-d)*(c+d) = (b-a)*(b+a) := by linarith only [ha,hb,hc,hd]
    apply le_of_mul_le_mul_right _ hp'
    rw [← mul_pow,he,mul_pow,sub_sq_comm b]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀
      (by unfold bit; positivity) (add_le_add (miss_ge h hy) (miss_ge h hx) |>.trans_eq (add_comm d c)) 2)
      (sq_nonneg _)
  have he : 2*(1-corr θ x y) = (a-b)^2 + (c-d)^2 := by
    change 2*(1-(a*b+c*d)) = _
    linarith only [ha,hb,hc,hd]
  have ht : (a-b)^2 ≤ θ*(x-y)^2 := by
    unfold a b bit
    rw [← mul_sub,mul_pow,sq_sqrt h]
    refine mul_le_mul_of_nonneg_left ?_ h
    rw [← sq_abs,← sq_abs (x-y)]
    exact pow_le_pow_left₀ (abs_nonneg _) (abs_abs_sub_abs_le_abs_sub _ _) _
  exact ⟨by unfold corr bit miss;positivity,
    by linarith only [he,sq_nonneg (a-b),sq_nonneg (c-d)],by linarith only [he,hh,ht]⟩

def mark (θ : ℝ) (v : Fin n → ℝ) (M : Finset (Fin n)) :=
  (∏ i ∈ M, bit θ (v i)) * ∏ i ∈ univ \ M, miss θ (v i)

def Small (θ : ℝ) (v : Fin n → ℝ) := ∀ i, θ*(v i)^2 ≤ 1/2

theorem mark_sq (h : 0 ≤ θ) {v : Fin n → ℝ} (hv : Small θ v) (M : Finset (Fin n)) :
    mark θ v M ^ 2 = bernoulliWeight univ (fun i => θ*(v i)^2) M := by
  simp only [mark,mul_pow,← prod_pow,bit_sq h,miss_sq (hv _),bernoulliWeight]
  congr 4 <;> exact Subsingleton.elim _ _

theorem full : (univ : Finset (Fin n)).powerset = univ := by ext; simp

theorem mark_unit (h : 0 ≤ θ) {v : Fin n → ℝ} (hv : Small θ v) :
    ∑ M, mark θ v M ^ 2 = 1 := by
  simp only [mark_sq h hv]
  simpa only [full] using bernoulliWeight_sum univ (fun i => θ*(v i)^2)

theorem inner (θ : ℝ) (v w : Fin n → ℝ) :
    ∑ M, mark θ v M * mark θ w M = ∏ i, corr θ (v i) (w i) := by
  unfold corr
  rw [prod_add,full]
  refine sum_congr rfl fun M _ => ?_
  simp only [mark,prod_mul_distrib]
  ring

theorem prod_bound (v : Fin n → ℝ) (hv : ∀ i, 0 ≤ v i ∧ v i ≤ 1) (S : Finset (Fin n)) :
    1 - ∏ i ∈ S, v i ≤ ∑ i ∈ S, (1 - v i) := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert i S hi ih =>
    rw [prod_insert hi,sum_insert hi]
    have hp : ∏ j ∈ S, v j ≤ 1 := prod_le_one (fun j _ => (hv j).1) (fun j _ => (hv j).2)
    linarith only [ih,mul_nonneg (sub_nonneg.mpr (hv i).2) (sub_nonneg.mpr hp)]

theorem mark_lip (h : 0 ≤ θ) {v w : Fin n → ℝ} (hv : Small θ v) (hw : Small θ w) :
    (∑ M, (mark θ v M-mark θ w M)^2) ≤ 2*θ*∑ i, (v i-w i)^2 := by
  have hc (i) := corr_le h (hv i) (hw i)
  have hh := prod_bound (fun i => corr θ (v i) (w i)) (fun i => ⟨(hc i).1,(hc i).2.1⟩) univ
  have ht : (∑ M, (mark θ v M-mark θ w M)^2) = 2*(1-∏ i, corr θ (v i) (w i)) := by
    simp only [sub_sq,sum_sub_distrib,sum_add_distrib,mark_unit h hv,mark_unit h hw,
      mul_assoc,← mul_sum,inner]
    ring
  rw [ht]
  refine (mul_le_mul_of_nonneg_left hh (by norm_num : (0:ℝ) ≤ 2)).trans ?_
  rw [mul_sum,mul_sum]
  exact sum_le_sum fun i _ => (hc i).2.2

theorem mark_card (h : 0 ≤ θ) {v : Fin n → ℝ} (hv : Small θ v) :
    (∑ M : Finset (Fin n), mark θ v M ^ 2 * M.card) = θ*∑ i, v i^2 := by
  have he (M : Finset (Fin n)) : (M.card : ℝ) = ∑ i, if i ∈ M then (1:ℝ) else 0 := by simp
  simp only [he,mul_sum,mul_ite,mul_one,mul_zero,mark_sq h hv]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  have hh := bernoulli_selected_probability univ (fun j => θ*v j^2) i (mem_univ i)
  rw [full] at hh
  refine Eq.trans (sum_congr rfl fun M _ => ?_) hh
  by_cases hi : i ∈ M <;> simp [hi]

theorem mark_void (h : 0 ≤ θ) {v : Fin n → ℝ} (hv : Small θ v) (S : Finset (Fin n)) :
    (∑ M : Finset (Fin n), if Disjoint M S then mark θ v M ^ 2 else 0) =
      ∏ i ∈ S, (1-θ*v i^2) := by
  let f (i) := if i ∈ S then 0 else θ*v i^2
  let g (i) := 1-θ*v i^2
  have hp : (∏ i, (f i + g i)) = ∏ i ∈ S, (1-θ*v i^2) := by
    rw [← prod_subset (subset_univ S) (fun i _ hi => by unfold f g;rw [if_neg hi];ring)]
    exact prod_congr rfl fun i hi => by unfold f g;rw [if_pos hi,zero_add]
  rw [← hp,prod_add,full]
  refine sum_congr rfl fun M _ => ?_
  by_cases hd : Disjoint M S
  · rw [if_pos hd,mark,mul_pow,← prod_pow,← prod_pow]
    exact congrArg₂ (· * ·) (prod_congr rfl fun i hi =>
      (bit_sq h _).trans (if_neg (disjoint_left.mp hd hi)).symm)
      (prod_congr rfl fun i _ => miss_sq (hv i))
  obtain ⟨i,hi,hs⟩ := not_disjoint_iff.mp hd
  rw [if_neg hd,prod_eq_zero hi (show f i = 0 from if_pos hs),zero_mul]

theorem mark_hit (h : 0 ≤ θ) {v : Fin n → ℝ} (hv : Small θ v) (S : Finset (Fin n)) :
    (∑ M : Finset (Fin n), if ¬Disjoint M S then mark θ v M ^ 2 else 0) =
      1 - ∏ i ∈ S, (1-θ*v i^2) := by
  rw [← mark_void h hv,← mark_unit h hv,← sum_sub_distrib]
  exact sum_congr rfl fun M _ => by by_cases hd : Disjoint M S <;> simp [hd]

theorem mark_lower (h : 0 ≤ θ) {v : Fin n → ℝ} (hv : Small θ v) (S : Finset (Fin n))
    (hs : θ*(∑ i ∈ S, v i^2) ≤ 1) :
    θ*(∑ i ∈ S, v i^2) ≤ 2*(1 - ∏ i ∈ S, (1-θ*v i^2)) := by
  let m := θ*(∑ i ∈ S, v i^2)
  have hm : 0 ≤ m := mul_nonneg h (sum_nonneg fun _ _ => sq_nonneg _)
  have hp : (∏ i ∈ S, (1-θ*v i^2)) ≤ exp (-m) := by
    unfold m
    rw [mul_sum,← sum_neg_distrib,exp_sum]
    exact prod_le_prod (fun i _ => by linarith [hv i])
      (fun i _ => by linarith only [add_one_le_exp (-(θ*v i^2))])
  rw [exp_neg] at hp
  have hh : (exp m)⁻¹ ≤ 1-m/2 := by
    rw [inv_le_iff_one_le_mul₀ (exp_pos _)]
    change m ≤ 1 at hs
    have he := mul_le_mul_of_nonneg_left (add_one_le_exp m) (show 0 ≤ 1-m/2 by linarith)
    nlinarith only [he,mul_nonneg hm (sub_nonneg.mpr hs)]
  change m ≤ _
  linarith only [hp,hh]
end
end Transition.RandomMark
#print axioms Transition.RandomMark.mark_lip
#print axioms Transition.RandomMark.mark_card
#print axioms Transition.RandomMark.mark_hit
#print axioms Transition.RandomMark.mark_lower