import Transition.BranchTableCount
import Transition.RelaxedAnchorEntropy

namespace Transition.EdgeTable
noncomputable section
open Finset Classical Relaxed Real
variable {N m : ℕ}

theorem double_main (m : ℕ) :
    factMain (2*m) = 2*((m:ℝ)*Real.log 2 + factMain m) := by
  by_cases hz : m = 0
  · simp [hz,factMain]
  unfold factMain
  rw [Nat.cast_mul,Nat.cast_ofNat,Real.log_mul (by norm_num) (by positivity)]
  ring

theorem double_factorial_error (hn : 0 < N) (hm : m ≤ N) (he : Even m) :
    factMain m ≤ 2*Real.log ((2^(m/2)*(m/2).factorial:ℕ):ℝ) ∧
    2*Real.log ((2^(m/2)*(m/2).factorial:ℕ):ℝ) ≤ factMain m + 2*(1+Real.log N) := by
  have hh : 2*(m/2) = m := by obtain ⟨k,hk⟩ := he; omega
  have ht := double_main (m/2)
  rw [hh] at ht
  have hf := fact_small ((Nat.div_le_self m 2).trans hm) hn
  have hp : 0 < ((m/2).factorial:ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
  rw [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,Real.log_mul (by positivity) hp.ne',Real.log_pow]
  constructor <;> linarith only [ht,hf.1,hf.2]

variable {A C : Type} [Fintype A] [Fintype C] [LinearOrder C]
variable (f : A → C) (p : Match A)

def cell (T : C × C → ℕ) (c : C × C) :=
  if c.1 < c.2 then (T c).factorial
  else if c.1 = c.2 then 2^(T c / 2)*(T c / 2).factorial else 1

theorem cell_pos (T : C × C → ℕ) (c : C × C) : 0 < cell T c := by
  unfold cell
  split_ifs
  · exact Nat.factorial_pos _
  · exact Nat.mul_pos (by positivity) (Nat.factorial_pos _)
  exact Nat.one_pos

theorem cell_prod (T : C × C → ℕ) : denominator T = ∏ c, cell T c := by
  let D := fun i => 2^(T (i,i)/2)*(T (i,i)/2).factorial
  have hd : (∏ c : C × C, if c.1 = c.2 then D c.1 else 1) = ∏ i, D i := by
    simp [Fintype.prod_prod_type]
  unfold denominator
  rw [← hd,prod_filter,← prod_mul_distrib]
  apply prod_congr rfl
  rintro ⟨a,b⟩ _
  by_cases h : a = b
  · subst b; simp [cell,D]
  simp [cell,h]

theorem cell_error (hn : 0 < Fintype.card A) (c : C × C) :
    let T := colorCount (label f p)
    let h := Real.log (cell T c) + Real.log (cell T c.swap)
    factMain (T c) ≤ h ∧ h ≤ factMain (T c) + 2*(1+Real.log (Fintype.card A)) := by
  intro T h
  have hs : T c = T c.swap := label_symm f p c
  have hu : T c ≤ Fintype.card A :=
    (single_le_sum (f:=T) (fun i _ => Nat.zero_le _) (mem_univ c)).trans_eq
      (sum_colorCount (label f p))
  obtain ⟨a,b⟩ := c
  have hh := fact_small hu hn
  have hl := Real.log_nonneg (by exact_mod_cast hn : (1:ℝ) ≤ Fintype.card A)
  have hb : factMain (T (a,b)) ≤ Real.log (T (a,b)).factorial ∧
      Real.log (T (a,b)).factorial ≤ factMain (T (a,b)) + 2*(1+Real.log (Fintype.card A)) :=
    ⟨hh.1,hh.2.trans (by linarith only [hl])⟩
  rcases lt_trichotomy a b with hab|hab|hab
  · simpa [h,cell,hab,hab.ne',not_lt_of_ge hab.le] using hb
  · subst b
    have he : Even (T (a,a)) := ⟨colorCount (code f p) (a,a),label_split f p (a,a)⟩
    simpa [h,cell,two_mul] using double_factorial_error hn hu he
  change T (a,b) = T (b,a) at hs
  simpa [h,cell,hab,hab.ne',not_lt_of_ge hab.le,← hs] using hb

theorem log_denominator (hn : 0 < Fintype.card A) :
    let T := colorCount (label f p)
    let h := 2*Real.log (denominator T)
    ∑ c, factMain (T c) ≤ h ∧
    h ≤ (∑ c, factMain (T c)) + (Fintype.card (C × C):ℝ)*(2*(1+Real.log (Fintype.card A))) := by
  intro T h
  have he : h = ∑ c, (Real.log (cell T c) + Real.log (cell T c.swap)) := by
    unfold h
    rw [cell_prod,Nat.cast_prod,Real.log_prod _ _ (fun c _ => Nat.cast_ne_zero.mpr (cell_pos _ _).ne'),
      sum_add_distrib,two_mul]
    exact congrArg (_+·) (Equiv.sum_comp (Equiv.prodComm C C) (fun c => Real.log (cell T c))).symm
  rw [he]
  refine ⟨sum_le_sum (fun c _ => (cell_error f p hn c).1),?_⟩
  simpa only [sum_add_distrib,sum_const,card_univ,nsmul_eq_mul] using
    sum_le_sum (s:=univ) (fun c _ => (cell_error f p hn c).2)
end
end Transition.EdgeTable
#print axioms Transition.EdgeTable.log_denominator


