import Transition.GeometryVacancyFineHitBlock
namespace Transition.Field.Fine.Hit
noncomputable section
open Real Finset Classical Filter Vacancy EscapeMarks
variable {n d : ℕ} {C : Type} [Fintype C]
variable {M A v δ : ℝ} {G : SimpleGraph (Fin n)} {H Y : Finset (Fin n)}


def mean (M : ℝ) (r _ : ℝ) := min r M
def square (M : ℝ) (r _ : ℝ) := (min r M)^2
def test (M K : ℝ) (r k : ℝ) := min r M * min k K

theorem mean_bounds (hM : 0 < M) : Bounded (mean M) M 1 := by
  intro r k hr _ _
  exact ⟨le_min hr hM.le,min_le_right _ _,by simpa [mean] using min_le_left r M⟩

theorem square_bounds (hM : 0 < M) : Bounded (square M) (M^2) M := by
  intro r k hr _ _
  have h := le_min hr hM.le
  exact ⟨sq_nonneg _,pow_le_pow_left₀ h (min_le_right _ _) _,
    (sq _).le.trans (mul_le_mul (min_le_right _ _) (min_le_left _ _) h hM.le)⟩

theorem test_bounds {K : ℝ} (hM : 0 < M) (hK : 0 ≤ K) :
    Bounded (test M K) (M*K) K := by
  intro r k hr _ hk
  have h := le_min hk hK
  exact ⟨mul_nonneg (le_min hr hM.le) h,
    mul_le_mul (min_le_right _ _) (min_le_right _ _) h hM.le,
    (mul_le_mul (min_le_left _ _) (min_le_right _ _) h hr).trans_eq (mul_comm _ _)⟩

theorem test_loss {r k K : ℝ} (hr' : r ≤ 1) :
    r*k-test M K r k ≤ k-min k K + K*(r-min r M) := by
  have h := mul_le_of_le_one_left (sub_nonneg.mpr (min_le_left k K)) hr'
  have h' := mul_le_mul_of_nonneg_right (min_le_right k K) (sub_nonneg.mpr (min_le_left r M))
  unfold test
  linarith only [h,h']

theorem bias (p w : C → ℝ) (J : C → Prop)
    (hp : ∀ c, 0 ≤ p c) (hone : ∑ c, p c = 1) (hw : ∀ c, 0 ≤ w c ∧ w c ≤ 0.5002)
    (hM : 0 < M) (hL : 0 ≤ L d) (hy : d*expectation p (markFlag J) ≤ 4*L d) :
    let q := expectation p (fun c => 1-w c)
    let b := expectation p (fun c => (1-w c)*markFlag J c)
    let a := exp (-(1.4998*d*expectation p w))
    let E := fun U => expectation (colorWeight (A:=Fin d) p) (block w J U)
    q^d-a/M ≤ E (mean M) ∧ E (mean M) ≤ q^d ∧ E (square M) ≤ a ∧
    d*b*q^(d-1)-(exp (-12*L d)+20*L d*(a/M)) ≤ E (test M (20*L d)) := by
  intro q b a E
  let P := colorWeight (A:=Fin d) p
  let R := vacancy (d:=d) (fun c => 1-w c)
  have hP : ∀ x, 0 ≤ P x := fun _ => prod_nonneg fun _ _ => hp _
  have hm : expectation P R = q^d := vacancy_mean _ _
  have hs : expectation P (fun x => R x ^ 2) ≤ a := sharp_second p w hp hone hw
  have ht : q^d - E (mean M) ≤ a/M := by
    rw [← hm]
    exact (truncation P R hP hM).1.trans (div_le_div_of_nonneg_right hs hM.le)
  refine ⟨by linarith only [ht],?_,?_,?_⟩
  · rw [← hm]
    exact sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (min_le_left _ _) (hP x)
  · exact le_trans (sum_le_sum fun x _ => mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (le_min (unit w J hw x).1 hM.le) (min_le_left _ _) 2) (hP x)) hs
  · have hR : expectation P (fun x => R x-min (R x) M) ≤ a/M := by
      simp only [expectation,mul_sub,sum_sub_distrib]
      rw [← hm] at ht
      exact ht
    rw [sub_le_comm]
    change d*expectation p (fun c => (1-w c)*markFlag J c)*q^(d-1)-_ ≤ _
    unfold q
    rw [← mark_weighted_mean (d:=d) p (fun c => 1-w c) (markFlag J)]
    refine le_trans ?_ (add_le_add (excess p J hp hone hy)
      (mul_le_mul_of_nonneg_left hR (by positivity : 0 ≤ 20*L d)))
    unfold E expectation
    rw [← sum_sub_distrib,mul_sum,← sum_add_distrib]
    apply sum_le_sum
    intro x _
    obtain ⟨h₁,h₂,h₃⟩ := unit w J hw x
    unfold P
    rw [← mul_sub,mul_left_comm (20*L d),← mul_add]
    exact mul_le_mul_of_nonneg_left (test_loss h₂) (hP x)

end
end Transition.Field.Fine.Hit
#print axioms Transition.Field.Fine.Hit.bias
