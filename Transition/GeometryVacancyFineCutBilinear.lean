import Transition.GeometryVacancyFineCutLinear
import Transition.GeometryVacancyFineCutPair
namespace Transition.Field.Fine.Cut
noncomputable section
open Real P8Hardcore Finset Classical Filter
variable {n d : ℕ} {G : Graph n} {S T : Finset (Fin n)}
variable {A B C M m τ η : ℝ} {x y w : Fin n → ℝ}


theorem fixed_set (hd : 0 < d) (hn : 0 < n) (hL : 1 ≤ L d)
    (hg : Grid d d n G) (hM : 0 ≤ M) (hM' : M ≤ 1)
    (hx : ∀ i, 0 ≤ x i ∧ x i ≤ M) (T : Finset (Fin n)) :
    |∑ j ∈ T, ((∑ i, x i*adjacencyEntry G i j)-vol x/N n d)| ≤
      (D d n*coefficient d x+E d*M)*T.card +
      (D d n*vol x)*√(T.card:ℝ) + E d*vol x := by
  let w := fun i => (∑ j ∈ T, adjacencyEntry G i j)-(T.card:ℝ)/N n d
  have hw (S : Finset (Fin n)) : |∑ i ∈ S, w i| ≤
      (D d n*√(T.card:ℝ)+E d)*S.card+(D d n*T.card)*√(S.card:ℝ)+E d*T.card := by
    rw [show (∑ i ∈ S, w i) = cutCount G S T-(S.card:ℝ)*T.card/N n d by
      unfold w cutCount; rw [sum_sub_distrib,sum_const,nsmul_eq_mul,mul_div_assoc]]
    exact pair_linear hd hn hL hg S T
  have h := linear_bound hd hn hL (by unfold D N; positivity) hw hM hM' hx
  refine le_trans (le_of_eq ?_) (h.trans_eq (by ring))
  apply congrArg abs
  unfold w vol
  simp only [mul_sub,sum_sub_distrib,sum_const,nsmul_eq_mul,← sum_mul,mul_sum]
  rw [sum_comm]
  ring

def bilinear (G : Graph n) (x y : Fin n → ℝ) :=
  ∑ i, x i*(∑ j, adjacencyEntry G i j*y j)

theorem weighted (hd : 0 < d) (hn : 0 < n) (hL : 1 ≤ L d)
    (hg : Grid d d n G) (hM : 0 ≤ M) (hM' : M ≤ 1)
    (hx : ∀ i, 0 ≤ x i ∧ x i ≤ M) (hm : 0 ≤ m) (hm' : m ≤ 1)
    (hy : ∀ i, 0 ≤ y i ∧ y i ≤ m) :
    |bilinear G x y-vol x*vol y/N n d| ≤
      vol x*(D d n*coefficient d y+E d*m) + vol y*(D d n*coefficient d x+E d*M) := by
  have hv : 0 ≤ vol x := sum_nonneg fun i _ => (hx i).1
  have h := linear_bound hd hn hL (by unfold D N; positivity)
    (fixed_set hd hn hL hg hM hM' hx) hm hm' hy
  refine le_trans (le_of_eq ?_) (h.trans_eq (by ring))
  apply congrArg abs
  unfold bilinear vol
  simp only [mul_sub,sum_sub_distrib,← sum_mul,mul_sum]
  have he : (∑ i, ∑ j, y j*(x i*adjacencyEntry G i j)) =
      ∑ i, ∑ j, x i*(adjacencyEntry G i j*y j) :=
    sum_congr rfl (fun i _ => sum_congr rfl (fun j _ => by ring))
  rw [← he,sum_comm,← mul_sum]
  ring

end
end Transition.Field.Fine.Cut
#print axioms Transition.Field.Fine.Cut.weighted

