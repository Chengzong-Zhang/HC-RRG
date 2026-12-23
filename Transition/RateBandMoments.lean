import Transition.RateBandLocal
import Transition.RateBandScalar

namespace Transition.Band
noncomputable section
open P8Hardcore Real Finset Filter Classical MeasureTheory
open scoped Topology
variable {d : ℕ} {l τ : ℝ} {μ : Measure (Star d)} {n : ℕ → ℕ}
  {G : ∀ k, Graph (n k)} {p : ∀ k, Fin (n k) → ℝ}

def moment (τ : ℝ) (μ : Measure (Star d)) (F : Row → ℝ) :=
  d*(∫ x, F (treeRow τ x) ∂μ)

def high (x : Row) := x.1
def low (x : Row) := x.2.1
def free (x : Row) := x.2.2.2.2
def lowEdges (x : Row) := low x*x.2.2.2.1
def freeEdges (x : Row) := free x*x.2.2.2.1

theorem Approx.limit (h : Approx G p τ μ) (F : Row → ℝ) (hf : Continuous F) :
    Tendsto (fun k => rateMass d (F ∘ graphRow (G k) τ (p k)))
      atTop (𝓝 (moment τ μ F)) :=
  (h F hf).const_mul (d:ℝ)

theorem Approx.linear (h : Approx G p τ μ)
    (F J K : Row → ℝ) (hf : Continuous F) (hj : Continuous J) (hk : Continuous K)
    (a b c : ℝ) (he : ∀ᵐ x ∂μ, a*F (treeRow τ x)+b*J (treeRow τ x)+c*K (treeRow τ x) ≤ 0) :
    a*moment τ μ F+b*moment τ μ J+c*moment τ μ K ≤ 0 := by
  let U := fun x => max 0 (a*F x+b*J x+c*K x)
  have hu : Continuous U := by unfold U; fun_prop
  have hz : moment τ μ U = 0 := by
    unfold moment
    have he' : (fun x => U (treeRow τ x)) =ᵐ[μ] 0 := by
      filter_upwards [he] with x hx
      exact max_eq_left hx
    rw [integral_eq_zero_of_ae he',mul_zero]
  rw [← hz]
  refine le_of_tendsto_of_tendsto'
    ((((h.limit F hf).const_mul a).add ((h.limit J hj).const_mul b)).add
      ((h.limit K hk).const_mul c)) (h.limit U hu) ?_
  intro k
  let g := graphRow (G k) τ (p k)
  have hh' := sum_le_sum (s:=univ) (fun i _ =>
    (show a*F (g i)+b*J (g i)+c*K (g i) ≤ U (g i) from le_max_right _ _))
  rw [sum_add_distrib,sum_add_distrib,← mul_sum,← mul_sum,← mul_sum] at hh'
  have ht := mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hh'
    (Nat.cast_nonneg (α:=ℝ) (n k))) (Nat.cast_nonneg (α:=ℝ) d)
  unfold g at ht
  simp only [rateMass,rateAvg,Function.comp_apply,div_eq_mul_inv] at ht ⊢
  linarith only [ht]

theorem Approx.tangents (h : Approx G p τ μ) (hl : 1 ≤ l)
    (hx : ∀ᵐ x ∂μ, Local d l (treeRow τ x)) :
    let M := moment τ μ low
    let W := moment τ μ free
    let Q := moment τ μ lowEdges
    let V := moment τ μ freeEdges
    (∀ t, Q+M*(1-t) ≤ l*W*exp (-t)) ∧
    (∀ t, W*(1+t)-(1+2*(1/L d^10))*V ≤ M*exp (t+1)) := by
  intro M W Q V
  have hc : Continuous low := by unfold low; fun_prop
  have hf : Continuous free := by unfold free; fun_prop
  constructor
  · intro t
    have ht := h.linear lowEdges low free (by unfold lowEdges; fun_prop) hc hf
      1 (1-t) (-(l*exp (-t))) (by
        filter_upwards [hx] with x he
        have hh := rate_tangent_upper he.2.2.1 he.2.2.2.2.1 t
        unfold lowEdges low free
        linarith only [hh])
    unfold Q M W
    linarith only [ht]
  · intro t
    have ht := h.linear free freeEdges low hf (by unfold freeEdges; fun_prop) hc
      (1+t) (-(1+2*(1/L d^10))) (-exp (t+1)) (by
        filter_upwards [hx] with x he
        have hh := rate_tangent_lower he.2.2.2.1 hl he.2.2.2.2.2 t
        unfold freeEdges low free
        linarith only [hh])
    unfold W V M
    linarith only [ht]

theorem coarse_mass (hL : 100 ≤ L d) (hl : 1 ≤ l) (hl' : l ≤ L d)
    {M W Q : ℝ} (hw : W ≤ d)
    (hq : M*M-(1/L d^4)*M*M-2000*L d^5*(1/L d^10)*M ≤ Q)
    (hu : ∀ t, Q+M*(1-t) ≤ l*W*exp (-t)) :
    M ≤ 2*L d := by
  by_contra! h
  have hp : 0 < L d := by linarith
  have hm : 0 < M := by linarith
  have hd : 0 < (d:ℝ) := by
    by_contra! hz
    have h₀ : (d:ℝ) = 0 := le_antisymm hz (Nat.cast_nonneg _)
    simp [L,h₀] at hp
  have h₁ : 1 ≤ L d := by linarith
  have h₂ : 1/L d^4 ≤ 0.1 :=
    (div_le_iff₀ (by positivity)).mpr (by
      linarith only [hL,le_self_pow₀ h₁ (by decide : (4:ℕ) ≠ 0)])
  have h₃ : 2000*L d^5*(1/L d^10) ≤ 0.25 := by
    rw [← mul_div_assoc,mul_one,div_le_iff₀ (by positivity)]
    linarith only [pow_le_pow_right₀ h₁ (by decide : 7 ≤ 10),
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num) hL 2)
        (pow_nonneg hp.le 5),pow_nonneg hp.le 5]
  have he := hu (L d)
  rw [exp_neg,show exp (L d) = d from exp_log hd,← div_eq_mul_inv] at he
  have hh : l*W/d ≤ l := (div_le_iff₀ hd).mpr (mul_le_mul_of_nonneg_left hw (by linarith))
  linarith only [he.trans hh,hq,hl',h,hL,mul_le_mul_of_nonneg_right h₂ (sq_nonneg M),
    mul_le_mul_of_nonneg_right h₃ hm.le,mul_le_mul_of_nonneg_right h.le hm.le,
    mul_le_mul_of_nonneg_right hL hm.le]

end
end Transition.Band
#print axioms Transition.Band.Approx.tangents
#print axioms Transition.Band.coarse_mass
