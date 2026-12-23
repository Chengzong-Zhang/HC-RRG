import Transition.GeometryVacancyLaw
import Transition.GeometryVacancyExceptional
import Transition.GeometryVacancyRound

namespace Transition.Vacancy
noncomputable section
open Classical Finset P8Hardcore Real
variable {n d : ℕ} {C : Type} [Fintype C]

def graphMoment (G : Graph n) (d : ℕ) (H : Finset (Fin n)) (f : Fin n → C)
    (blank : C) (r : C → ℝ) :=
  r blank + graphSlot G d H f (fun c => r c-r blank)

theorem graph_moment_eq [NeZero d] {G : Graph n} {p : P8Hardcore.Pairing (Stub n d)}
    (hp : Realizes G p) (H : Finset (Fin n)) [Nonempty (Outside H)]
    (f : Fin n → C) (blank : C) (r : C → ℝ) :
    expectation (slotLaw (splitSlots H d) (vertexColor H d f) blank p) r =
      graphMoment G d H f blank r := by
  have hs : ∑ c, slotLaw (splitSlots H d) (vertexColor H d f) blank p c = 1 := empirical_sum _
  rw [graphMoment,← graph_slot_eq hp H f blank _ (sub_self _)]
  simp only [expectation,mul_sub,sum_sub_distrib,← sum_mul,hs,one_mul]
  ring

def hitMean (d : ℕ) (q v : ℝ) := q^d-(q-v)^d

theorem scored_bias (p w : C → ℝ) (Y : C → Prop) (hp : ∀ c, 0 ≤ p c)
    (hone : ∑ c, p c = 1) {M : ℝ} (hM : 0 < M) (hw : ∀ c, 0 ≤ w c ∧ w c ≤ 0.514) :
    let q := expectation p (fun c => 1-w c)
    let v := expectation p (fun c => if Y c then 1-w c else 0)
    let m := expectation (colorWeight (A:=Fin d) p) (scored w Y M)
    0 ≤ hitMean d q v-m ∧ hitMean d q v-m ≤ exp (-(1.486*d*expectation p w))/M := by
  intro q v m
  let U : (Fin d → C) → ℝ := vacancy (fun c => 1-w c)
  let P : (Fin d → C) → ℝ := colorWeight p
  have hP : ∀ x, 0 ≤ P x := fun _ => prod_nonneg (fun _ _ => hp _)
  have h₀ : hitMean d q v = expectation P (fun x => if hits Y x then U x else 0) :=
    (vacancy_hit_mean p (fun c => 1-w c) Y).symm
  have hh (x : Fin d → C) : 0 ≤ (if hits Y x then U x else 0)-scored w Y M x ∧
      (if hits Y x then U x else 0)-scored w Y M x ≤ U x-min (U x) M := by
    change 0 ≤ (if hits Y x then U x else 0)-(if hits Y x then min (U x) M else 0) ∧
      (if hits Y x then U x else 0)-(if hits Y x then min (U x) M else 0) ≤ U x-min (U x) M
    split_ifs <;> simp [sub_nonneg.mpr (min_le_left (U x) M)]
  rw [h₀]
  constructor
  · unfold m
    rw [sub_nonneg]
    apply sum_le_sum
    intro x _
    exact mul_le_mul_of_nonneg_left (sub_nonneg.mp (hh x).1) (hP x)
  · refine le_trans ?_ ((truncation P U hP hM).1.trans
      (div_le_div_of_nonneg_right (vacancy_second_bound p w hp hone hw) hM.le))
    unfold m expectation
    rw [← sum_sub_distrib,← sum_sub_distrib]
    apply sum_le_sum
    intro x _
    change P x*_ - P x*_ ≤ P x*_ - P x*_
    rw [← mul_sub,← mul_sub]
    exact mul_le_mul_of_nonneg_left (hh x).2 (hP x)

end
end Transition.Vacancy
#print axioms Transition.Vacancy.scored_bias
