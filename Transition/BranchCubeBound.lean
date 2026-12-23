import Transition.BranchCubeSharp
namespace Transition.BranchCube
open Classical Function Finset
noncomputable section

variable {b : ℕ} {q : ℝ}

def slope (f : Cube b → ℝ) (i : Fin b) (x : Cube b) :=
  f (update x i true)-f (update x i false)

def coeff (q : ℝ) (u : Bool) := if u then 1-q else -q

theorem average_bit (q : ℝ) (f : Cube b → ℝ) (i : Fin b) :
    expect b q f =
      expect b q (fun x => q*f (update x i true)+(1-q)*f (update x i false)) := by
  induction b with
  | zero => exact Fin.elim0 i
  | succ b ih =>
    rw [expect_mix,expect_mix]
    refine Fin.cases ?_ (fun i => ?_) i
    · apply congrArg
      funext x
      simp only [mix,slice,Fin.update_cons_zero]
      ring
    · rw [ih (mix q f) i]
      apply congrArg
      funext x
      simp only [mix,slice,← Fin.cons_update]
      ring

theorem bit_id (q : ℝ) (f : Cube b → ℝ) (i : Fin b) :
    expect b q (fun x => coeff q (x i)*slope f i x*f x) =
      expect b q (cost q f i) := by
  rw [average_bit q _ i]
  apply congrArg
  funext x
  simp only [coeff,slope,cost,update_self,update_idem,Bool.false_eq_true,if_false,if_true]
  ring

theorem bit_cost1 (q : ℝ) (f : Cube b → ℝ) (i : Fin b) :
    expect b q (fun x => if x i then ((1-q)*slope f i x)^2 else 0) =
      (1-q)*expect b q (cost q f i) := by
  rw [average_bit q _ i]
  simp only [expect,mul_sum]
  refine sum_congr rfl fun x _ => ?_
  simp only [slope,cost,update_self,update_idem,Bool.false_eq_true,if_false,if_true]
  ring

theorem bit_cost0 (q : ℝ) (f : Cube b → ℝ) (i : Fin b) :
    q * expect b q (fun x => if x i then 0 else (slope f i x)^2) =
      expect b q (cost q f i) := by
  rw [average_bit q _ i]
  simp only [expect,mul_sum]
  refine sum_congr rfl fun x _ => ?_
  simp only [slope,cost,update_self,update_idem,Bool.false_eq_true,if_false,if_true]
  ring

theorem energy_upper (hq : 0 ≤ q) (hu : q ≤ 1) (f : Cube b → ℝ) :
    energy b q f ≤ (b:ℝ)*(sqNorm b q f-(expect b q f)^2) := by
  have h (i : Fin b) : expect b q (cost q f i) ≤ sqNorm b q f-(expect b q f)^2 := by
    let m := expect b q f
    have he : sqNorm b q (fun x => f x-m) = sqNorm b q f-(expect b q f)^2 := by
      have hs : sqNorm b q (fun x => f x-m) =
          sqNorm b q f-2*m*expect b q f+expect b q (fun _ => m^2) := by
        simp only [sqNorm,expect,mul_sum,← sum_sub_distrib,← sum_add_distrib]
        exact sum_congr rfl fun _ _ => by ring
      rw [hs,expect_const]
      unfold m
      ring
    rw [← he,sqNorm,average_bit q (fun x => (f x-m)^2) i]
    apply sum_le_sum
    intro x _
    apply mul_le_mul_of_nonneg_left _ (mass_nonneg hq hu x)
    unfold cost
    dsimp only
    linarith only [sq_nonneg (q*f (update x i true)+(1-q)*f (update x i false)-m)]
  simpa only [energy,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] using sum_le_sum (s:=univ) (fun i _ => h i)

end
end Transition.BranchCube
#print axioms Transition.BranchCube.energy_upper
