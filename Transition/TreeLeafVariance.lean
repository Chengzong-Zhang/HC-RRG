import Transition.SmallActivityVariance
import Mathlib.Analysis.SpecialFunctions.Log.Basic

namespace Transition.TreeLeafVariance
open Classical Finset P8Hardcore Real
noncomputable section

/-- The three independent sets of an edge, in order: empty, leaf only,
parent only. The two fugacities are a and b, respectively. -/
def edgeMass (a b : ℝ) (i : Fin 3) := (if i = 0 then 1 else if i = 1 then a else b)/(1+a+b)

def edgeObservable (A B C : ℝ) (i : Fin 3) := if i = 0 then A else if i = 1 then B else C

def leafConditional (a A B C : ℝ) (i : Fin 3) := if i = 2 then C else (A+a*B)/(1+a)

def parentConditional (b A B C : ℝ) (i : Fin 3) := if i = 1 then B else (A+b*C)/(1+b)

def parentMass (a b : ℝ) (occupied : Bool) := (if occupied then b else 1+a)/(1+a+b)

private theorem sum_three (f : Fin 3 → ℝ) : ∑ i, f i = f 0 + (f 1 + f 2) := by
  rw [Fin.sum_univ_succ,Fin.sum_univ_two]
  rfl

private theorem edge_index_facts :
    (0 : Fin 3) ≠ 2 ∧ (1 : Fin 3) ≠ 2 ∧ (1 : Fin 3) ≠ 0 ∧
    (2 : Fin 3) ≠ 0 ∧ (2 : Fin 3) ≠ 1 ∧ (0 : Fin 3) ≠ 1 := by decide

theorem leaf_local_variance {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (A B C : ℝ) :
    mean (edgeMass a b) (fun i => (edgeObservable A B C i-leafConditional a A B C i)^2) =
      a/((1+a)*(1+a+b))*(B-A)^2 := by
  have h₁ : 0 < 1+a := by positivity
  have h₂ : 0 < 1+a+b := by positivity
  obtain ⟨h02,h12,h10,h20,h21,h01⟩ := edge_index_facts
  norm_num [mean,sum_three,edgeMass,edgeObservable,leafConditional,h02,h12,h10,h20,h21,h01]
  field_simp [h₁.ne',h₂.ne'] <;> ring

theorem parent_local_variance {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (A B C : ℝ) :
    mean (edgeMass a b) (fun i => (edgeObservable A B C i-parentConditional b A B C i)^2) =
      b/((1+b)*(1+a+b))*(C-A)^2 := by
  have h₁ : 0 < 1+b := by positivity
  have h₂ : 0 < 1+a+b := by positivity
  obtain ⟨h02,h12,h10,h20,h21,h01⟩ := edge_index_facts
  norm_num [mean,sum_three,edgeMass,edgeObservable,parentConditional,h02,h12,h10,h20,h21,h01]
  field_simp [h₁.ne',h₂.ne'] <;> ring

theorem reduced_variance {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (A B C : ℝ) :
    variance (parentMass a b) (fun occupied => if occupied then C else (A+a*B)/(1+a)) =
      b*(1+a)/(1+a+b)^2*(C-(A+a*B)/(1+a))^2 := by
  have h₁ : 0 < 1+a := by positivity
  have h₂ : 0 < 1+a+b := by positivity
  simp only [variance,mean,Fintype.sum_bool,parentMass,Bool.false_eq_true,if_false,if_true]
  field_simp [h₁.ne',h₂.ne'] <;> ring

/-- Equation (24) of arXiv:2307.07727v4 orders the leaf variance and Q3
in the reverse direction. This is the single-edge test with unit activities. -/
theorem q3_strictly_less_than_leaf_variance :
    (1/(1:ℝ))*(1/(1+1))*(1/(1+1))*parentMass 1 1 true <
      mean (edgeMass 1 1) (fun i => (edgeObservable 0 1 0 i-leafConditional 1 0 1 0 i)^2) := by
  rw [leaf_local_variance (by norm_num) (by norm_num)]
  norm_num [parentMass]

def cost (x : ℝ) := 1000*(1+x)^2*exp (1.3*x)

/-- With the actual conditional variances, the one-edge instance of
the weighted leaf-removal inequality used in Lemma 3.1 fails. -/
theorem weighted_leaf_counterexample :
    (cost (1/100)-1) *
        mean (edgeMass (1/100) 1) (fun i =>
          (edgeObservable 0 1 (-1/2) i-leafConditional (1/100) 0 1 (-1/2) i)^2) +
      cost 1 *
        mean (edgeMass (1/100) 1) (fun i =>
          (edgeObservable 0 1 (-1/2) i-parentConditional 1 0 1 (-1/2) i)^2) <
      cost (1/(1+1/100)) *
        variance (parentMass (1/100) 1)
          (fun occupied => if occupied then (-1/2) else (0+(1/100)*1)/(1+1/100)) := by
  rw [leaf_local_variance (by norm_num) (by norm_num),
    parent_local_variance (by norm_num) (by norm_num),
    reduced_variance (by norm_num) (by norm_num)]
  let E := exp (13/10:ℝ)
  have hE : 1 ≤ E := one_le_exp (by norm_num)
  have hsmall : exp (13/1000:ℝ) ≤ 1000/987 := by
    have h := log_le_sub_one_of_pos (show (0:ℝ) < 987/1000 by norm_num)
    have h' : (13/1000:ℝ) ≤ -log (987/1000) := by linarith only [h]
    simpa only [exp_neg,exp_log (show (0:ℝ) < 987/1000 by norm_num),inv_div] using exp_le_exp.mpr h'
  have hshift : E*(1-13/1010) ≤ exp (130/101:ℝ) := by
    have he : exp (130/101:ℝ) = E*exp (-13/1010) := by
      unfold E
      rw [← exp_add]
      norm_num
    rw [he]
    rw [show (1-13/1010:ℝ) = (-13/1010:ℝ)+1 by ring]
    exact mul_le_mul_of_nonneg_left (add_one_le_exp (-13/1010:ℝ)) (zero_le_one.trans hE)
  unfold cost
  have hL :
      (1000*(1+(1/100:ℝ))^2*exp (1.3*(1/100))-1) *
          ((1/100:ℝ)/((1+1/100)*(1+1/100+1))*(1-0)^2) +
        1000*(1+(1:ℝ))^2*exp (1.3*1)*(1/((1+1)*(1+1/100+1))*(-1/2-0)^2) ≤
      (1000*(1+(1/100:ℝ))^2*(1000/987)-1) *
          ((1/100:ℝ)/((1+1/100)*(1+1/100+1))*(1-0)^2) +
        1000*(1+(1:ℝ))^2*E*(1/((1+1)*(1+1/100+1))*(-1/2-0)^2) := by
    have h₁ : exp (1.3*(1/100:ℝ)) ≤ 1000/987 := by convert hsmall using 2 <;> norm_num
    have h₂ : exp (1.3*(1:ℝ)) = E := by unfold E; congr 1; norm_num
    rw [h₂]
    gcongr
  have hR :
      1000*(1+(1/(1+1/100):ℝ))^2*(E*(1-13/1010)) *
        (1*(1+1/100)/(1+1/100+1)^2*((-1/2:ℝ)-(0+(1/100)*1)/(1+1/100))^2) ≤
      1000*(1+(1/(1+1/100):ℝ))^2*exp (1.3*(1/(1+1/100))) *
        (1*(1+1/100)/(1+1/100+1)^2*((-1/2:ℝ)-(0+(1/100)*1)/(1+1/100))^2) := by
    have hh : E*(1-13/1010) ≤ exp (1.3*(1/(1+1/100):ℝ)) := by
      convert hshift using 2 <;> norm_num
    gcongr
  refine lt_of_le_of_lt hL (lt_of_lt_of_le ?_ hR)
  norm_num
  nlinarith only [hE]

end
end Transition.TreeLeafVariance

#print axioms Transition.TreeLeafVariance.q3_strictly_less_than_leaf_variance
#print axioms Transition.TreeLeafVariance.weighted_leaf_counterexample
