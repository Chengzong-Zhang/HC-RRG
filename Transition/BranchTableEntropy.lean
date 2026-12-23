import Transition.BranchOverlapTable
import Transition.RelaxedAnchorEntropy
import Transition.BranchTableHead

namespace Transition.EdgeTable
noncomputable section
open Classical Finset Relaxed Relaxed.Endpoint Real
variable {A C : Type} [Fintype A] [Fintype C]

theorem empirical_eq (f : A → C) (i : C) :
    empirical f i = (colorCount f i:ℝ)/Fintype.card A := by
  rw [empirical,as_sum]
  simp

theorem total_mass (f : A → C) (h : 0 < Fintype.card A) :
    ∑ c, empirical f c = 1 := by
  simp only [empirical_eq,← sum_div,← Nat.cast_sum,sum_colorCount]
  exact div_self (by positivity)

theorem main_empirical (f : A → C) (hn : 0 < Fintype.card A) :
    ∑ c, factMain (colorCount f c) = factMain (Fintype.card A) +
      (Fintype.card A:ℝ)*avg (empirical f) (fun c => Real.log (empirical f c)) := by
  have h (c : C) : (colorCount f c:ℝ) = Fintype.card A * empirical f c := by
    rw [empirical_eq,mul_div_cancel₀ _ (by positivity)]
  simp_rw [fun c => fact_density hn (h c)]
  rw [sum_add_distrib,← mul_sum,← sum_mul,← Nat.cast_sum,sum_colorCount]
  unfold factMain
  change Fintype.card A * avg (empirical f) (fun c => Real.log (empirical f c)) +
    Fintype.card A * (Real.log (Fintype.card A) - 1) = _
  ring

variable (f : A → C) (p : Match A)

theorem marginal_left : Projects (empirical (label f p)) (empirical f) Prod.fst := by
  intro g
  rw [avg_empirical,avg_empirical]
  rfl

theorem marginal_right : Projects (empirical (label f p)) (empirical f) Prod.snd := by
  intro g
  rw [avg_empirical,avg_empirical]
  exact congrArg (fun x : ℝ => x / Fintype.card A) (Equiv.sum_comp p.val (fun a => g (f a)))

theorem main_identity (hn : 0 < Fintype.card A) :
    let R := empirical (label f p)
    let Q := empirical f
    (∑ c, factMain (colorCount f c)) -
      (∑ z, factMain (colorCount (label f p) z))/2 - factMain (Fintype.card A)/2 =
    -(Fintype.card A:ℝ)*kl R (fun z => Q z.1 * Q z.2)/2 := by
  have h0 (z) : 0 ≤ empirical (label f p) z := by rw [empirical_eq]; positivity
  dsimp only
  rw [main_empirical f hn, main_empirical _ hn,
    kl_projection h0 (marginal_left f p) (marginal_right f p)]
  ring

end
end Transition.EdgeTable
#print axioms Transition.EdgeTable.main_identity

