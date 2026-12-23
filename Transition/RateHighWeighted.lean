import Transition.RateHighMoments
import Transition.RateThin

namespace Transition
noncomputable section
open P8Hardcore Real Finset Classical Filter
variable {n d : ℕ} {G : Graph n}

/-- Extending the count estimate to all sizes makes the independent thinning
argument an exact finite expectation identity, without concentration losses. -/
def RateThinWeighted (d n : ℕ) (G : Graph n) :=
  ∀ r : Fin n → ℝ, (∀ i, 0 ≤ r i ∧ r i ≤ 1) →
    d*rateAvg r ≤ 2*L d+8*Real.log (L d)*(1+d*rateAvg (fun i => r i*rateAdj G r i)/2)/L d

theorem rate_thin_weighted (h : RateThinAll d n G) : RateThinWeighted d n G := by
  intro r hr
  let b := bernoulliWeight univ r
  let T := (univ : Finset (Fin n)).powerset
  have hb : ∑ S ∈ T, b S = 1 := bernoulliWeight_sum univ r
  have hs : ∑ S ∈ T, b S*S.card = ∑ i, r i := rate_size_moment r
  have hc : ∑ S ∈ T, b S*cutCount G S S = ∑ i, r i*rateAdj G r i := rate_cut_moment G r
  have ht (S : Finset (Fin n)) : b S*S.card/N n d ≤
      b S*(2*L d+8*Real.log (L d)/L d)+
        b S*cutCount G S S*(8*Real.log (L d)/L d/(2*N n d)) := by
    have hh := mul_le_mul_of_nonneg_left (h S) (bernoulliWeight_nonneg univ r hr S)
    unfold b
    simp only [div_eq_mul_inv] at hh ⊢
    linarith only [hh]
  have hh := sum_le_sum (s:=T) (fun S _ => ht S)
  rw [← sum_div,hs,sum_add_distrib,← sum_mul,← sum_mul,hb,hc] at hh
  unfold rateAvg
  simp only [N,div_eq_mul_inv,mul_inv_rev,inv_inv] at hh ⊢
  linarith only [hh]

theorem rate_thin_weighted_whp : ∀ᶠ d in atTop,
    WithHighProbabilityDegree d (RateThinWeighted d) := by
  filter_upwards [rate_thin_all_whp] with d h
  exact whp_pair h h (fun _ _ _ hh _ => rate_thin_weighted hh)

theorem rate_sample_edges (G : Graph n) {r w : Fin n → ℝ}
    (hr : ∀ i, 0 ≤ r i ∧ r i ≤ 3*w i) :
    rateAvg (fun i => r i*rateAdj G r i) ≤ 9*rateAvg (fun i => w i*rateAdj G w i) := by
  have hw (i : Fin n) : 0 ≤ w i := by linarith [(hr i).1,(hr i).2]
  have ha (i j : Fin n) : 0 ≤ adjacencyEntry G i j := by unfold adjacencyEntry; split <;> simp
  unfold rateAvg rateAdj
  rw [← mul_div_assoc, mul_sum]
  refine div_le_div_of_nonneg_right (sum_le_sum ?_) (Nat.cast_nonneg _)
  intro i _
  simp only [mul_sum]
  apply sum_le_sum
  intro j _
  have hh := mul_le_mul (hr i).2 (hr j).2 (hr j).1 ((hr i).1.trans (hr i).2)
  linarith only [mul_le_mul_of_nonneg_left hh (ha i j)]

theorem rate_h_error (h : RateThinWeighted d n G) (hl : 1 ≤ L d)
    {r w e : Fin n → ℝ} {θ : ℝ} (hθ : 0 < θ)
    (hr : ∀ i, 0 ≤ r i ∧ r i ≤ 1 ∧ r i ≤ 3*w i)
    (hp : ∀ i, w i/θ + (36*Real.log (L d)/L d)*(w i*rateAdj G w i) ≤ r i+e i) :
    d*rateAvg w ≤ θ*(2*L d+8*Real.log (L d)/L d+d*rateAvg e) := by
  have hu := h r (fun i => ⟨(hr i).1,(hr i).2.1⟩)
  have he := rate_sample_edges G (w:=w) (r:=r) (fun i => ⟨(hr i).1,(hr i).2.2⟩)
  have h₁ := div_le_div_of_nonneg_right (sum_le_sum (s:=univ) (fun i _ => hp i))
    (Nat.cast_nonneg n : 0 ≤ (n:ℝ))
  rw [sum_add_distrib,sum_add_distrib,← sum_div,← mul_sum] at h₁
  have h₂ := mul_le_mul_of_nonneg_left he
    (mul_nonneg (Nat.cast_nonneg (α:=ℝ) d) (div_nonneg (log_nonneg hl) (zero_le_one.trans hl)))
  apply (div_le_iff₀' hθ).mp
  unfold rateAvg at h₂ hu ⊢
  simp only [div_eq_mul_inv] at h₁ h₂ hu ⊢
  linarith only [mul_le_mul_of_nonneg_left h₁ (Nat.cast_nonneg (α:=ℝ) d),h₂,hu]

theorem rate_h_absorb (h : RateThinWeighted d n G) (hl : 1 ≤ L d)
    {r w : Fin n → ℝ} {θ : ℝ} (hθ : 0 < θ)
    (hr : ∀ i, 0 ≤ r i ∧ r i ≤ 1 ∧ r i ≤ 3*w i)
    (hp : ∀ i, w i/θ + (36*Real.log (L d)/L d)*(w i*rateAdj G w i) ≤ r i) :
    d*rateAvg w ≤ θ*(2*L d+8*Real.log (L d)/L d) := by
  simpa only [rateAvg,sum_const_zero,zero_div,mul_zero,add_zero] using
    rate_h_error h hl hθ hr (w:=w) (e:=fun _ => 0) (fun i => by simpa only [add_zero] using hp i)

end
end Transition
#print axioms Transition.rate_thin_weighted_whp
#print axioms Transition.rate_h_absorb
