import Transition.GeometryVacancyFieldLocal

namespace Transition.Field
noncomputable section
open P8Hardcore Real Finset Classical Filter
open Vacancy
variable {l β : ℝ} {n d : ℕ} {G : Graph n} {H : Finset (Fin n)} {p : Fin n → ℝ}

def neighbors (G : Graph n) (i : Fin n) := univ.filter (G.Adj i)
def row (G : Graph n) (p : Fin n → ℝ) (i : Fin n) := ∑ j ∈ neighbors G i, p j
def branch (G : Graph n) (p : Fin n → ℝ) (i : Fin n) :=
  ∑ j ∈ neighbors G i, phi (p i) (p j)
def defect (G : Graph n) (l : ℝ) (p : Fin n → ℝ) (i : Fin n) :=
  z l (p i)-branch G p i

structure Equations (G : Graph n) (l : ℝ) (p : Fin n → ℝ) : Prop where
  activity : 0 < l
  bounded : l ≤ 1.05
  sites : ∀ i, 0 < p i ∧ p i ≤ l/(1+l)
  edges : ∀ i j, G.Adj i j → p i+p j < 1
  exactness : ∀ i, defect G l p i = 0

namespace Equations
variable (e : Equations G l p)
include e

theorem range (i : Fin n) : 0 < p i ∧ p i ≤ 0.514 := by
  have hl := e.activity
  exact ⟨(e.sites i).1,(e.sites i).2.trans ((div_le_iff₀ (by positivity)).mpr
    (by linarith [e.bounded]))⟩

theorem row_le (i : Fin n) : row G p i ≤ z l (p i) := by
  have h := e.exactness i
  unfold defect at h
  rw [sub_eq_zero.mp h]
  exact branch_bound _ e.range (e.sites i).1 (fun j hj => e.edges i j (mem_filter.mp hj).2)

theorem logistic (i : Fin n) : h (log l-z l (p i)) = p i := by
  have hl := e.activity
  have hp := (e.sites i).1
  have hq : 0 < 1-p i := by linarith [(e.range i).2]
  have he : exp (log l-z l (p i)) = p i/(1-p i) := by
    rw [exp_sub,exp_log hl,z,exp_log (by positivity)]
    field_simp
    ring
  rw [h,he]
  field_simp
  <;> ring

theorem joint_test (i : Fin n) :
    ∑ j, adjacencyEntry G i j*h (log l-z l (p j)) ≤ z l (p i) := by
  simp only [e.logistic,adjacencyEntry,ite_mul,one_mul,zero_mul,← sum_filter]
  exact e.row_le i

theorem low_equation (r : Ready d β) (hH : ∀ i ∉ H, p i ≤ power d (-β)) (i : Fin n)
    (hi : i ∉ H) :
    let R := raw G H (high (· ∈ H) p) i
    let M := row G (low (· ∈ H) p) i
    0 < R ∧ 0 ≤ log (l*R/p i)-M ∧ log (l*R/p i)-M ≤ 8*power d (-β)*(L d+M) := by
  have h := local_low r (neighbors G i) e.range (A:=(· ∈ H)) hH (e.sites i).1
    (hH i hi) e.activity e.bounded
  have he := e.exactness i
  unfold defect branch at he
  simp only [he,abs_zero,mul_zero,add_zero] at h
  simp only [raw,if_pos hi]
  exact h

theorem low_bound (r : Ready d β) (hH : ∀ i ∉ H, p i ≤ power d (-β)) (i : Fin n) :
    low (· ∈ H) p i ≤ l*raw G H (high (· ∈ H) p) i := by
  by_cases hi : i ∈ H
  · simp [low,raw,hi]
  obtain ⟨hR,hM,_⟩ := e.low_equation r hH i hi
  have hd : 0 < power d (-β) := rpow_pos_of_pos r.hp _
  have hn : 0 ≤ row G (low (· ∈ H) p) i :=
    sum_nonneg (fun j _ => (low_range e.range (A:=(· ∈ H)) hH hd.le j).1)
  have hl := e.activity
  have hp := (e.sites i).1
  have hlog := hn.trans (sub_nonneg.mp hM)
  simp only [low,if_neg hi]
  exact (one_le_div hp).mp ((log_nonneg_iff (div_pos (mul_pos hl hR) hp)).mp hlog)
end Equations
end
end Transition.Field
#print axioms Transition.Field.Equations.joint_test
#print axioms Transition.Field.Equations.low_equation
#print axioms Transition.Field.Equations.low_bound

