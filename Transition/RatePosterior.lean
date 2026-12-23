import Transition.RateProduct

namespace Transition.Band
noncomputable section
open Real Finset Classical
variable {d : ℕ} {l : ℝ} {A : Type} [Fintype A]

def attachedChild (l : ℝ) (b : Fin d → Branch A) (i : Fin d) :=
  (∑ s : Bool × (Fin d → A), if (b i).occupied (s.2 i) then attach l b s else 0)/attachZ l b

theorem attach_marked (b : Fin d → Branch A) (i : Fin d) :
    (∑ s : Fin d → A, if (b i).occupied (s i) then attach l b (false,s) else 0) =
      (b i).p * ∏ j, (b j).Z := by
  let w := fun j a => if j = i then (b j).occ a else (b j).weight a
  have he (s : Fin d → A) : (if (b i).occupied (s i) then attach l b (false,s) else 0) =
      ∏ j, w j (s j) := by
    have h : (∏ j ∈ univ.erase i, w j (s j)) =
        ∏ j ∈ univ.erase i, (b j).weight (s j) :=
      prod_congr rfl (fun j hj => if_neg (mem_erase.mp hj).1)
    simp only [attach,Bool.false_eq_true,if_false]
    rw [← mul_prod_erase _ _ (mem_univ i),← mul_prod_erase univ (fun j => w j (s j))
      (mem_univ i),h]
    simp [w,Branch.occ,ite_mul]
  simp_rw [he]
  rw [← Fintype.prod_sum w,← mul_prod_erase _ _ (mem_univ i),
    ← mul_prod_erase univ (fun j => (b j).Z) (mem_univ i)]
  have h : (∏ j ∈ univ.erase i, ∑ a, w j a) = ∏ j ∈ univ.erase i, (b j).Z := by
    apply prod_congr rfl
    intro j hj
    simp [w,(mem_erase.mp hj).1,Branch.Z]
  rw [h,show (∑ a, w i a) = (b i).Z*(b i).p by simpa only [w,if_true] using (b i).split.1]
  ring

theorem attached_child (hl : 0 ≤ l) (b : Fin d → Branch A) (i : Fin d) :
    attachedChild l b i = (1-(joinBranch l hl b).p)*(b i).p := by
  have hs (s : Fin d → A) :
      (if (b i).occupied (s i) then attach l b (true,s) else 0) = 0 := by
    split
    · rename_i hi
      have h : ∏ j, (b j).vacant (s j) = 0 := prod_eq_zero (mem_univ i)
        (by simp [Branch.vacant,hi])
      simp [attach,h]
    · exact rfl
  unfold attachedChild
  rw [Fintype.sum_prod_type,Fintype.sum_bool]
  simp only [hs,sum_const_zero,zero_add,attach_marked]
  have he : (∏ j, (b j).Z) = attachZ l b*(1-(joinBranch l hl b).p) := by
    have hh := (joinBranch l hl b).split.2
    rw [Fintype.sum_prod_type,Fintype.sum_bool] at hh
    change (∑ _s : Fin d → A, (0:ℝ))+(∑ s : Fin d → A, attach l b (false,s)) =
      attachZ l b*(1-(joinBranch l hl b).p) at hh
    rw [sum_const_zero,zero_add,attach_zero] at hh
    exact hh
  rw [he,div_eq_iff (attach_pos hl b).ne']
  ring

def attachedStar (l : ℝ) (hl : 0 ≤ l) (b : Fin d → Branch A) : Star d :=
  ((joinBranch l hl b).p,attachedChild l b)

theorem attached_star (hl : 0 ≤ l) (b : Fin d → Branch A) :
    attachedStar l hl b = posterior l (fun j => (b j).p) := by
  unfold attachedStar posterior
  simp only [funext (attached_child hl b),attach_root]

theorem attached_branch_upper (hl : 0 < l) (b : Fin d → Branch A) :
    0 ≤ (joinBranch l hl.le b).p ∧ (joinBranch l hl.le b).p ≤ l/(1+l) := by
  refine ⟨(joinBranch l hl.le b).range.1,?_⟩
  rw [attach_root]
  let a := ∏ j, (1-(b j).p)
  have ha : 0 ≤ a := prod_nonneg (fun j _ => sub_nonneg.mpr (b j).range.2)
  have hb : a ≤ 1 := prod_le_one (fun j _ => sub_nonneg.mpr (b j).range.2)
    (fun j _ => sub_le_self _ (b j).range.1)
  change l*a/(1+l*a) ≤ l/(1+l)
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [mul_le_mul_of_nonneg_left hb hl.le]

/-- The exterior may arbitrarily forbid configurations in the branches below
the grandchildren. The root and its neighbors are genuine Gibbs marginals. -/
theorem finite_tree_aligned (hd : 0 < d) (hl : 0 < l)
    (b : Fin d → Fin (d-1) → Fin (d-1) → Branch A) :
    Aligned l (attachedStar l hl.le
      (fun i => joinBranch l hl.le (fun j => joinBranch l hl.le (b i j)))) := by
  rw [attached_star]
  have he (i : Fin d) := attach_root hl.le (fun j => joinBranch l hl.le (b i j))
  simp_rw [he]
  exact aligned_branches hd hl (fun i j => (joinBranch l hl.le (b i j)).p)
    (fun i j => attached_branch_upper hl _)

end
end Transition.Band
#print axioms Transition.Band.finite_tree_aligned
