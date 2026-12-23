import Transition.RateBandMoments
import Transition.RateBandR

namespace Transition.Band
noncomputable section
open P8Hardcore Real Finset Filter Classical MeasureTheory
open scoped Topology
variable {d : ℕ} {l τ B : ℝ} {μ : Measure (Star d)} {n : ℕ → ℕ}
  {G : ∀ k, Graph (n k)} {p : ∀ k, Fin (n k) → ℝ}

theorem Approx.total (h : Approx G p τ μ) :
    moment τ μ high+moment τ μ low = d*(∫ x, x.1 ∂μ) := by
  have hu := (h.limit high (by unfold high; fun_prop)).add (h.limit low (by unfold low; fun_prop))
  have hh := h.limit (fun y => high y+low y) (by unfold high low; fun_prop)
  have he : (fun x : Star d => high (treeRow τ x)+low (treeRow τ x)) = fun x => x.1 := by
    funext x
    simp only [treeRow,high,low,upper,lower]
    split <;> simp
  unfold moment at hh
  rw [he] at hh
  refine tendsto_nhds_unique (hu.congr ?_) hh
  intro k
  simp only [rateMass,rateAvg,Function.comp_apply,sum_add_distrib,add_div,mul_add]

theorem Approx.high_bound (h : Approx G p τ μ) (r : RateHighReady d B)
    (hl : 1 ≤ l) (hlB : l ≤ B)
    (hg : ∀ᶠ k in atTop, RateThinWeighted d (n k) (G k))
    (hw : ∀ k i, 0 ≤ upper τ (p k i))
    (hx : ∀ᵐ x ∂μ, Local d l (treeRow τ x)) :
    moment τ μ high ≤ (l/(1+l))*(2*L d+8*Real.log (L d)/L d) := by
  let F := fun x : Row => ratePenalty d l x.1 x.2.2.1
  have hc : Continuous F := by unfold F ratePenalty rateTrial; fun_prop
  have he : moment τ μ F = 0 := by
    have he' : (fun x => F (treeRow τ x)) =ᵐ[μ] 0 := by
      filter_upwards [hx] with x hx'
      exact rate_penalty_zero r hl hlB hx'.1 hx'.2.1
    unfold moment
    rw [integral_eq_zero_of_ae he',mul_zero]
  have hp := h.limit F hc
  rw [he] at hp
  have ha := h.limit high (by unfold high; fun_prop)
  have hb := (hp.const_add (2*L d+8*Real.log (L d)/L d)).const_mul (l/(1+l))
  rw [add_zero] at hb
  refine le_of_tendsto_of_tendsto ha hb ?_
  filter_upwards [hg] with k hk
  exact rate_high_robust hk r.hL hl (upper τ ∘ p k) (hw k)

theorem Approx.free_bound (h : Approx G p τ μ) (hd : 0 < d) (hL : 100 ≤ L d)
    (ht : 1/(2*L d^10) ≤ τ) (ht' : τ ≤ 1/L d^10)
    (hg : ∀ᶠ k in atTop, 0 < n k ∧ RateR d (n k) (G k))
    (hw : ∀ k i, 0 ≤ p k i ∧ p k i ≤ 1)
    (hm : moment τ μ high < 2.5*L d) :
    let D := moment τ μ high
    let W := moment τ μ free
    W ≤ 2*exp (L d-D)+L d^15 ∧
      (D ≤ L d-18*log (L d) → exp (L d-D)/2 ≤ W) := by
  intro D W
  let a := fun k => rateMass d (upper τ ∘ p k)
  let b := fun k => rateMass d (free ∘ graphRow (G k) τ (p k))
  have ha : Tendsto a atTop (𝓝 D) := h.limit high (by unfold high; fun_prop)
  have hb : Tendsto b atTop (𝓝 W) := h.limit free (by unfold free; fun_prop)
  have he : ∀ᶠ k in atTop, b k ≤ 2*exp (L d-a k)+L d^15 ∧
      (a k ≤ L d-17*log (L d) → exp (L d-a k)/2 ≤ b k) := by
    filter_upwards [hg,ha.eventually (gt_mem_nhds hm)] with k hk hmk
    refine finite_R hd hk.1 hL hk.2 (univ.filter (fun j => τ < p k j)) (upper τ ∘ p k)
      (fun i => (graph_range (G k) (p k) (hw k) hL ht' i).1) ?_ ?_
      (show a k ≤ 2.5*L d from le_of_lt hmk)
    · intro i hi
      simp only [mem_filter,mem_univ,true_and] at hi
      exact if_neg hi
    · intro i hi
      have ht₁ := (mem_filter.mp hi).2
      simpa only [Function.comp_apply,upper,if_pos ht₁] using ht.trans ht₁.le
  have hh := (Real.continuous_exp.tendsto (L d-D)).comp ((tendsto_const_nhds (x:=L d)).sub ha)
  constructor
  · exact le_of_tendsto_of_tendsto hb ((hh.const_mul 2).add_const (L d^15))
      (he.mono fun _ h' => h'.1)
  · intro hD
    have hp : 0 < log (L d) := log_pos (by linarith)
    have h₁ : D < L d-17*log (L d) := by linarith only [hD,hp]
    refine le_of_tendsto_of_tendsto (hh.div_const 2) hb ?_
    filter_upwards [he,ha.eventually (gt_mem_nhds h₁)] with k hk hm'
    exact hk.2 (le_of_lt hm')

end
end Transition.Band
#print axioms Transition.Band.Approx.free_bound
