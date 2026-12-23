import Transition.TreeLeafVariance

namespace Transition.TreeLeafVariance
open Classical Finset P8Hardcore Real
noncomputable section

def rationalCost (c K x : ℝ) := K*(1+x)/(1-c*x)

/-- These weights repair the exact leaf inequality on any fixed
activity interval below one. The denominator must stay positive. -/
theorem rational_leaf_inequality {a b c K : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : 1 < c) (hK : 0 < K)
    (ha' : c*a < 1) (hb' : c*b < 1) (hbudget : K/c ≤ K-1)
    (A B C : ℝ) :
    rationalCost c K (b/(1+a)) *
        variance (parentMass a b) (fun occupied => if occupied then C else (A+a*B)/(1+a)) ≤
      (rationalCost c K a-1) *
        mean (edgeMass a b) (fun i => (edgeObservable A B C i-leafConditional a A B C i)^2) +
      rationalCost c K b *
        mean (edgeMass a b) (fun i => (edgeObservable A B C i-parentConditional b A B C i)^2) := by
  let y := b/(1+a)
  let p := a/(1+a)
  let Z := 1+a+b
  have ha₀ : 0 < 1+a := by positivity
  have hb₀ : 0 < 1+b := by positivity
  have hZ : 0 < Z := by unfold Z; positivity
  have hc₀ : 0 < c := zero_lt_one.trans hc
  have hpa : 0 < 1-c*a := sub_pos.mpr ha'
  have hpb : 0 < 1-c*b := sub_pos.mpr hb'
  have hy : 0 < y := div_pos hb ha₀
  have hyb : y < b := (div_lt_iff₀ ha₀).mpr (by nlinarith only [mul_pos ha hb])
  have hpy : 0 < 1-c*y :=
    sub_pos.mpr ((mul_lt_mul_of_pos_left hyb hc₀).trans hb')
  have hy₀ : 0 < 1+y := by positivity
  have hp : 0 < p := div_pos ha ha₀
  have hcost : K ≤ rationalCost c K a := by
    unfold rationalCost
    apply (le_div_iff₀ hpa).mpr
    nlinarith only [mul_nonneg hK.le ha.le,mul_nonneg hK.le (mul_nonneg hc₀.le ha.le)]
  have hcoef : K/c ≤ rationalCost c K a-1 := by linarith only [hbudget,hcost]
  have hyid : b-y = b*p := by unfold y p; field_simp [ha₀.ne']; ring
  let H := K*b/(1-c*y)
  let U := K*b/(1-c*b)
  let Q := (1-c*b)/(c*b)
  have hUdiff : U-H = (K*b*c*(b-y))/((1-c*b)*(1-c*y)) := by
    unfold U H
    field_simp [hpb.ne',hpy.ne'] <;> ring
  have hD : 0 ≤ U-H := by
    rw [hUdiff]
    exact div_nonneg (mul_nonneg (by positivity) (sub_nonneg.mpr hyb.le)) (by positivity)
  have hcross : (U-H)*Q = H*p := by
    rw [hUdiff,hyid]
    unfold H Q
    field_simp [hb.ne',hc₀.ne',hpb.ne',hpy.ne'] <;> ring
  have hQp : Q+p = (1-c*y)/(c*b) := by
    unfold Q
    field_simp [hb.ne',hc₀.ne']
    nlinarith only [congrArg (fun t => c*t) hyid]
  have hKP : H*p*(Q+p) = K/c*p := by
    rw [hQp]
    unfold H
    field_simp [hb.ne',hc₀.ne',hpy.ne'] <;> ring
  have hsquare : (U-H)*Q^2 = K/c*p-H*p^2 := by
    rw [pow_two,← mul_assoc,hcross]
    linear_combination hKP
  have hquad (v w : ℝ) : H*(w-p*v)^2 ≤ U*w^2+(K/c)*p*v^2 := by
    have he : U*w^2+(K/c)*p*v^2-H*(w-p*v)^2 = (U-H)*(w+Q*v)^2 := by
      calc
        _ = (U-H)*w^2+2*(H*p)*w*v+(K/c*p-H*p^2)*v^2 := by ring
        _ = _ := by rw [← hcross,← hsquare]; ring
    exact sub_nonneg.mp (he.symm ▸ mul_nonneg hD (sq_nonneg _))
  rw [leaf_local_variance ha hb,parent_local_variance ha hb,reduced_variance ha hb]
  apply le_of_mul_le_mul_right _ hZ
  have hleft : (rationalCost c K y *
      (b*(1+a)/Z^2*(C-(A+a*B)/(1+a))^2))*Z = H*((C-A)-p*(B-A))^2 := by
    unfold rationalCost H
    rw [show C-(A+a*B)/(1+a) = C-A-p*(B-A) by unfold p; field_simp [ha₀.ne']; ring]
    have hzy : (1+y)*(1+a) = Z := by unfold y Z; field_simp [ha₀.ne'] <;> ring
    calc
      _ = (K*b/(1-c*y))*((C-A)-p*(B-A))^2*((1+y)*(1+a)/Z) := by
        field_simp [hZ.ne',hpy.ne'] <;> ring
      _ = _ := by rw [hzy,div_self hZ.ne',mul_one]
  have hright : ((rationalCost c K a-1) * (a/((1+a)*Z)*(B-A)^2) +
      rationalCost c K b * (b/((1+b)*Z)*(C-A)^2))*Z =
      U*(C-A)^2 + (rationalCost c K a-1)*p*(B-A)^2 := by
    unfold U p rationalCost
    field_simp [ha₀.ne',hb₀.ne',hZ.ne',hpa.ne',hpb.ne'] <;> ring
  change (rationalCost c K y * (b*(1+a)/Z^2*(C-(A+a*B)/(1+a))^2))*Z ≤ _
  rw [hleft,hright]
  refine (hquad (B-A) (C-A)).trans ?_
  exact add_le_add_left
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hcoef hp.le) (sq_nonneg _)) _

end
end Transition.TreeLeafVariance

#print axioms Transition.TreeLeafVariance.rational_leaf_inequality
