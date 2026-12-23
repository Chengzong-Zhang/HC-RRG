import Transition.SmallActivityTruncate
namespace Transition.Spread
open P8Hardcore Finset Real Part Amp Local
noncomputable section
open Classical
set_option maxHeartbeats 800000
variable {n : ℕ} (G : Graph n) (u : Fin n → ℝ) (g : Field G) (R : State G → ℝ)

def upper (i : Fin n) (f : State G → ℝ) :=
  mean (hardCore G u) (fun X => if i ∈ X.val then f X else 0)
def birth (i : Fin n) (f : State G → ℝ) :=
  mean (hardCore G u) (fun X => if h : Available G X i then u i * f (insertState G X i h) else 0)

theorem raw_balance {V : Type} [Fintype V] (J : SimpleGraph V) (v : V → ℝ) (i : V)
    (f F : State J → ℝ) (hp : ∀ X, i ∉ X.val → F X = 0)
    (hn : ∀ X, i ∈ X.val → F X = f X) :
    raw J v F = raw J v (fun X => if h : Available J X i then v i * f (insertState J X i h) else 0) := by
  rw [raw_site J v i,raw_site J v i]
  refine sum_congr rfl fun X hx => ?_
  have hi := (mem_filter.mp hx).2
  by_cases h : Available J X i
  · have hm : i ∈ (insertState J X i h).val := mem_insert_self _ _
    have hh : ¬ Available J (insertState J X i h) i := fun h' => h'.1 hm
    simp [h,hp X hi,hn _ hm,hh]
  simp [h,hp X hi]

theorem db (hu : ∀ i, 0 < u i) (i : Fin n) (f : State G → ℝ) :
    upper G u i f = birth G u i f := by
  rw [upper,birth,mean_idx,mean_idx]
  apply mul_left_cancel₀ (partition_pos G u (fun i => (hu i).le)).ne'
  rw [← raw_eq G u hu,← raw_eq G u hu]
  exact raw_balance G u i f _ (fun _ h => if_neg h) (fun _ h => if_pos h)

def dbErr (i : Fin n) (f : State G → ℝ) :=
  upper G u i (fun X => (R X)^2*f X) -
    mean (hardCore G u) (fun X => if h : Available G X i then
      u i * ((R X)^2 * f (insertState G X i h)) else 0)

theorem sq_increment (x y t z : ℝ) (hz : |z| ≤ 1) :
    2*t*(x^2*z-y^2*z) ≤ (x-y)^2 + t^2*(2*x^2+2*y^2) := by
  have h := pow_le_pow_left₀ (abs_nonneg _) hz 2
  rw [sq_abs,one_pow] at h
  linarith only [sq_nonneg (x-y-t*(x+y)*z),mul_le_mul_of_nonneg_left h (sq_nonneg (t*(x+y))),
    sq_nonneg (t*(x-y))]

theorem db_estimate (hu : ∀ i, 0 < u i) (hu' : ∀ i, u i ≤ 1.05) (i : Fin n)
    (f : State G → ℝ) (hf : ∀ X, |f X| ≤ 1) (t : ℝ) :
    2*t*dbErr G u R i f ≤ siteCost G u R i +
      t^2*(2*birth G u i (fun X => (R X)^2) + 2.1*mean (hardCore G u) (fun X => (R X)^2)) := by
  rw [dbErr,db G u hu,Trunc.site_birth G u hu]
  unfold birth mean
  simp only [← sum_sub_distrib,mul_sum,← sum_add_distrib]
  refine sum_le_sum fun X _ => ?_
  have hp := (hardCore_pos G u hu X).le
  by_cases h : Available G X i
  · simp only [dif_pos h,birthGradient]
    let x := R (insertState G X i h)
    let y := R X
    have hh := mul_le_mul_of_nonneg_left
      (sq_increment x y t _ (hf (insertState G X i h))) (mul_nonneg hp (hu i).le)
    have he := mul_le_mul_of_nonneg_left (hu' i) (mul_nonneg hp (sq_nonneg (t*y)))
    unfold x y at *
    linarith only [hh,he]
  have hi := hu i
  simp only [dif_neg h,birthGradient,zero_pow (by decide : 2 ≠ 0),mul_zero,sub_zero,zero_add]
  positivity
end
end Transition.Spread
#print axioms Transition.Spread.db_estimate
