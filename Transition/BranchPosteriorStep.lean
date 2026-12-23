import Transition.BranchReconstructionLimit

namespace Transition.BranchPosterior
open Classical Finset P8Hardcore Real
noncomputable section

variable {Ω : Type} [Fintype Ω]

private theorem vacancy_mean (μ W : Ω → ℝ) (hμ : IsProbability μ) :
    mean μ (fun x => 1-W x) = 1-mean μ W := by
  simp only [mean,mul_sub,mul_one,sum_sub_distrib,hμ.2]

private theorem vacancy_variance (μ W : Ω → ℝ) (hμ : IsProbability μ) :
    variance μ (fun x => 1-W x) = variance μ W := by
  unfold variance
  rw [vacancy_mean μ W hμ]
  unfold mean
  exact sum_congr rfl fun x _ => by ring

theorem packet_posterior_step (b : ℕ) (μ W : Ω → ℝ) (hμ : IsProbability μ)
    {l q : ℝ} (hl : 0 ≤ l) (hq : 0 ≤ q) (hq' : q < 1) (hm : mean μ W = q)
    (hW : ∀ x, 0 ≤ W x ∧ W x ≤ 1) (hfix : l*(1-q)^b*(1-q) = q) :
    let μ₀ := productWeight (b := b) μ
    let U := packet (fun x => 1-W x) (b := b)
    let ν := observedLaw μ₀ U l q
    let p := posterior l ∘ U
    let m := mean μ (fun x => (1-W x)^2)
    IsProbability ν ∧ mean ν p = q ∧ (∀ w, 0 ≤ p w ∧ p w ≤ l/(1+l)) ∧
      variance ν p ≤ ((1-q)*l^2*b*m^(b-1))*variance μ W := by
  intro μ₀ U ν p m
  have hU (w : Fin b → Ω) : 0 ≤ U w ∧ U w ≤ 1 :=
    ⟨prod_nonneg (fun j _ => sub_nonneg.mpr (hW (w j)).2),
      prod_le_one (fun j _ => sub_nonneg.mpr (hW (w j)).2) (fun j _ => sub_le_self _ (hW (w j)).1)⟩
  have hUmean : mean μ₀ U = (1-q)^b := by
    rw [show mean μ₀ U = _ from packet_mean μ _ b,vacancy_mean μ W hμ,hm]
  obtain ⟨hν,hp,hp'⟩ := posterior_variance μ₀ U (productWeight_probability μ hμ b)
    (fun w => (hU w).1) hl hq hq' (by
      rw [hUmean]
      calc
        _ = l*(1-q)^b*(1-q) := by ring
        _ = q := hfix)
  refine ⟨hν,hp,fun w => ?_,?_⟩
  · change 0 ≤ l*U w/(1+l*U w) ∧ l*U w/(1+l*U w) ≤ l/(1+l)
    have hpos : 0 < 1+l*U w := by linarith only [mul_nonneg hl (hU w).1]
    have hpos' : 0 < 1+l := by linarith
    refine ⟨div_nonneg (mul_nonneg hl (hU w).1) hpos.le,?_⟩
    apply (div_le_div_iff₀ hpos hpos').mpr
    nlinarith only [mul_le_mul_of_nonneg_left (hU w).2 hl]
  · have hv := packet_variance μ (fun x => 1-W x) hμ (fun x => sub_nonneg.mpr (hW x).2) b
    rw [vacancy_variance μ W hμ] at hv
    exact hp'.trans ((mul_le_mul_of_nonneg_left hv (mul_nonneg (sub_nonneg.mpr hq'.le) (sq_nonneg l))).trans_eq (by ring))

theorem packet_posterior_uniform : ∀ ε : ℝ, 0 < ε → ∃ B : ℕ, ∀ b ≥ B,
    ∀ (μ W : Ω → ℝ) (l q : ℝ), IsProbability μ → 0 ≤ l → l ≤ 2 → 0 ≤ q → q < 1 →
      mean μ W = q → (∀ x, 0 ≤ W x ∧ W x ≤ l/(1+l)) → l*(1-q)^b*(1-q) = q →
      let μ₀ := productWeight (b := b) μ
      let U := packet (fun x => 1-W x) (b := b)
      variance (observedLaw μ₀ U l q) (posterior l ∘ U) ≤ ε*variance μ W := by
  intro ε hε
  obtain ⟨B,hB⟩ := reconstruction_uniform ε hε
  refine ⟨B,fun b hb μ W l q hμ hl hl' hq hq' hm hW hfix => ?_⟩
  have hl'': l/(1+l) ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
  have hqm : q ≤ l/(1+l) := by
    rw [← hm,mean]
    refine (sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (hW x).2 (hμ.1 x)).trans_eq ?_
    rw [← sum_mul,hμ.2,one_mul]
  have h₂ := vacant_second_moment μ W hμ hl hm hW
  have hstep := (packet_posterior_step b μ W hμ hl hq hq' hm
    (fun x => ⟨(hW x).1,(hW x).2.trans hl''⟩) hfix).2.2.2
  have hv : 0 ≤ variance μ W := sum_nonneg fun x _ => mul_nonneg (hμ.1 x) (sq_nonneg _)
  have hnon : 0 ≤ mean μ (fun x => (1-W x)^2) := sum_nonneg fun x _ => mul_nonneg (hμ.1 x) (sq_nonneg _)
  exact hstep.trans (mul_le_mul_of_nonneg_right (hB b hb l q _ hl hl' hq hqm hnon h₂ hfix) hv)

end
end Transition.BranchPosterior

#print axioms Transition.BranchPosterior.packet_posterior_step
#print axioms Transition.BranchPosterior.packet_posterior_uniform
