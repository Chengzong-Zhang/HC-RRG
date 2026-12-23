import Transition.BranchTableFiber

namespace Transition.EdgeTable
noncomputable section
open Classical Finset
variable {A C : Type} [Fintype A] [Fintype C] [LinearOrder C]
variable (f : A → C) (p : Match A)

def denominator (T : C × C → ℕ) :=
  (∏ c : C × C with c.1 < c.2, (T c).factorial) *
  ∏ i, 2 ^ (T (i,i) / 2) * (T (i,i) / 2).factorial

theorem denominator_pos (T : C × C → ℕ) : 0 < denominator T := by
  unfold denominator
  exact mul_pos (prod_pos fun _ _ => Nat.factorial_pos _)
    (prod_pos fun _ _ => mul_pos (by positivity) (Nat.factorial_pos _))

theorem count_denominator :
    (∏ c, (colorCount (code f p) c).factorial) *
      (∏ x, if (code f p x).1 = (code f p x).2 then 2 else 1) =
    denominator (colorCount (label f p)) := by
  let T := colorCount (label f p)
  let g := fun c : C × C => if c.1 = c.2 then (2:ℕ) else 1
  have hg : (∏ x, g (code f p x)) = ∏ c, g c ^ colorCount (code f p) c := by
    rw [← Finset.prod_fiberwise' univ (code f p) g]
    apply prod_congr rfl
    intro c _
    rw [prod_const]
    have hc : #{x | code f p x = c} = colorCount (code f p) c := by
      rw [← Fintype.card_subtype]
      unfold colorCount
      congr 1
      exact Subsingleton.elim _ _
    rw [hc]
  let D (i : C) := 2 ^ (T (i,i)/2) * (T (i,i)/2).factorial
  have hd : (∏ c : C × C, if c.1 = c.2 then D c.1 else 1) = ∏ i, D i := by
    simp [Fintype.prod_prod_type]
  change _ * (∏ x, g (code f p x)) =
    (∏ c : C × C with c.1 < c.2, (T c).factorial) * ∏ i, D i
  rw [hg,← hd,prod_filter,← prod_mul_distrib,← prod_mul_distrib]
  apply prod_congr rfl
  rintro ⟨a,b⟩ _
  rw [code_count]
  rcases lt_trichotomy a b with h|h|h
  · simp [g,T,h,h.ne]
  · subst b
    simp [g,D,T,mul_comm]
  simp [g,not_lt_of_ge h.le,h.ne']

/-- Number of pairings realizing any feasible integer endpoint table T.
A witness p implements feasibility, including parity of diagonal cells.
The empirical frequencies in the paper are T(c,c') / card A. -/
theorem table_count (T : C × C → ℕ) (hT : colorCount (label f p) = T) :
    Fintype.card {q : Match A // T = colorCount (label f q)} =
      (∏ c, (colorCount f c).factorial) / denominator T := by
  subst T
  have h := table_count_unpacked f p
  rw [count_denominator] at h
  exact Nat.eq_div_of_mul_eq_left (denominator_pos _).ne' h

end
end Transition.EdgeTable
#print axioms Transition.EdgeTable.table_count


