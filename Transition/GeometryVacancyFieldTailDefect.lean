import Transition.GeometryVacancyFieldTailLow
import Transition.GeometryVacancyFieldRadial

namespace Transition.Band
noncomputable section
open Filter Classical MeasureTheory Real Finset Field

private theorem neighbor_range {d : ℕ} {l : ℝ} {x : Star d}
    (e : TreeEquation l x) (hl : 0 < l) (hl' : l ≤ 1.05) (j : Fin d) :
    0 < x.2 j ∧ x.2 j ≤ 0.514 := by
  have hθ : l/(1+l) ≤ 0.514 := (div_le_iff₀ (by positivity)).mpr (by linarith)
  exact ⟨(e.2.2.1 j).1,(e.2.2.1 j).2.1.trans hθ⟩

/-- The signed local inequality behind `cr:defect`, with the actual
low and high parts of the branch difference. -/
theorem Aligned.signed_defect {d : ℕ} {l a τ : ℝ} {x : Star d} (e : Aligned l x)
    (hl : 0 < l) (hl' : l ≤ 1.05) (ha : Reference d l a) (ha' : a ≤ 0.01)
    (hτ : a ≤ τ) (hτ' : τ ≤ 0.01) :
    let v := phi a a
    let r := if τ < x.1 then 0 else phi a x.1-v
    let rN := ∑ j, if τ < x.2 j then 0 else phi a (x.2 j)-v
    let bN := ∑ j, if τ < x.2 j then phi a (x.2 j)-v else 0
    |r| * |z l x.1-z l a| ≤ -(r*rN)-r*bN ∧
      -(r*rN)-r*bN ≤ -(r*rN)+v*bN := by
  intro v r rN bN
  have eq := e.equation hl
  have hn := neighbor_range eq hl hl'
  have hv : 0 ≤ v := ha.1.le.trans (phi_diag ha.1.le ha').1
  have hb : 0 ≤ bN := by
    apply sum_nonneg
    intro j _
    by_cases hj : τ < x.2 j
    · have h := hτ.trans hj.le
      simp only [if_pos hj]
      exact (sub_nonneg.mpr h).trans (phi_order ha.1.le ha' ha.1.le h (hn j).2).1
    · simp [hj]
  have hs : rN+bN = (∑ j, phi a (x.2 j))-z l a := by
    calc
      rN+bN = ∑ j, (phi a (x.2 j)-v) := by
        rw [← sum_add_distrib]
        refine sum_congr rfl fun j _ => ?_
        by_cases hj : τ < x.2 j <;> simp [hj]
      _ = _ := by
        rw [sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,ha.2.2]
  by_cases hx : τ < x.1
  · simp [r,hx,mul_nonneg hv hb]
  have hs' : x.1 ≤ 0.01 := (le_of_not_gt hx).trans hτ'
  have hr : r = phi a x.1-v := by simp [r,hx]
  have hrv : -v ≤ r := by
    rw [hr]
    have hh := phi_lower ha.1.le eq.1.le (by linarith)
    linarith only [hh,eq.1]
  have hsigned := (radial hl ha.1 ha' eq.1 hs').2.2.2
  change |phi a x.1-v| * |z l x.1-z l a| = -(phi a x.1-v)*(z l x.1-z l a) at hsigned
  rw [← hr] at hsigned
  have hmono : r*(rN+bN) ≤ r*(z l x.1-z l a) := by
    rw [hs,eq.2.2.2]
    rcases le_total a x.1 with h|h
    · have hr' : 0 ≤ r := by
        rw [hr]
        exact (sub_nonneg.mpr h).trans (phi_order ha.1.le ha' ha.1.le h (hs'.trans (by norm_num))).1
      refine mul_le_mul_of_nonneg_left (sub_le_sub ?_ le_rfl) hr'
      exact sum_le_sum (fun j _ => phi_mono ha.1.le h (hn j).1.le (eq.2.2.1 j).2.2)
    · have hr' : r ≤ 0 := by
        rw [hr]
        exact sub_nonpos.mpr (sub_nonneg.mp ((sub_nonneg.mpr h).trans
          (phi_order ha.1.le ha' eq.1.le h (ha'.trans (by norm_num))).1))
      refine mul_le_mul_of_nonpos_left (sub_le_sub ?_ le_rfl) hr'
      exact sum_le_sum (fun j _ => phi_mono eq.1.le h (hn j).1.le (by linarith [(hn j).2]))
  refine ⟨?_,?_⟩
  · linarith only [hsigned,hmono,mul_add r rN bN]
  · linarith only [mul_le_mul_of_nonneg_right hrv hb]

end
end Transition.Band
#print axioms Transition.Band.Aligned.signed_defect
