import Transition.SmallActivityHerbstMGF
import Transition.SmallActivityHerbstEnergy
import Transition.SmallActivityHerbstTransport
namespace Transition.Herbst
open P8Hardcore Finset Real Filter Topology
noncomputable section
open Classical
set_option maxHeartbeats 800000
variable {S : Type} [Fintype S] (μ f : S → ℝ)

theorem conditional_transport (hμ : IsProbability μ) (H : S → ℝ) (hH : ∀ x, 0 ≤ H x)
    (P : S → S → ℝ) (hP : IsKernel P) (hr : IsReversible μ P)
    {B : ℝ} (hB : 0 ≤ B) (hf : ∀ x, Centered (P x) f B) :
    (mean μ (fun i => H i * f i))^2 ≤
      4*(B*mean μ H)*mean μ (fun x => phiEnt (P x) H) := by
  have hm : 0 ≤ mean μ H := sum_nonneg fun i _ => mul_nonneg (hμ.1 i) (hH i)
  refine quadratic (mul_nonneg hB hm) fun t => ?_
  rw [← mean_step hP hr H,← mean_step hP hr (fun i => H i * f i)]
  unfold mean
  rw [mul_sum,mul_sum,sum_mul,← sum_add_distrib]
  refine sum_le_sum fun x _ => ?_
  dsimp only
  have hp : IsProbability (P x) := ⟨hP.1 x,hP.2 x⟩
  have hz : 0 ≤ mean (P x) H := sum_nonneg fun i _ => mul_nonneg (hp.1 i) (hH i)
  have hh := (variational (P x) f hp H hH t).trans
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left (hf x t) hz))
  change t * (μ x * mean (P x) (fun i => H i*f i)) ≤
    μ x * phiEnt (P x) H + B * (μ x * mean (P x) H) * t^2
  linarith only [mul_le_mul_of_nonneg_left hh (hμ.1 x)]

theorem transport_split (hμ : IsProbability μ) (H : S → ℝ) (hH : ∀ x, 0 ≤ H x)
    (P : S → S → ℝ) (hP : IsKernel P) (hr : IsReversible μ P)
    {B D : ℝ} (hB : 0 ≤ B) (hD : 0 ≤ D)
    (h₁ : Centered μ (fun x => step P f x - mean μ f) D)
    (h₂ : ∀ x, Centered (P x) (fun y => f y - step P f y) B) :
    (mean μ (fun i => H i * f i) - mean μ H * mean μ f)^2 ≤
      8*mean μ H*(D*phiEnt μ H + B*mean μ (fun x => phiEnt (P x) H)) := by
  let a := mean μ (fun i => H i * (step P f i - mean μ f))
  let b := mean μ (fun i => H i * (f i - step P f i))
  have he : mean μ (fun i => H i * f i) - mean μ H * mean μ f = a + b := by
    unfold a b
    simp only [mean,mul_sub,sum_sub_distrib,← mul_assoc,← sum_mul]
    ring
  have h3 := transport μ _ hμ H hH hD h₁
  have h4 := conditional_transport μ _ hμ H hH P hP hr hB h₂
  rw [he]
  unfold a b
  linarith only [h3,h4,sq_nonneg (mean μ (fun i => H i * (step P f i - mean μ f)) -
    mean μ (fun i => H i * (f i - step P f i)))]

open Local
theorem subgauss {V : Type} [Fintype V] (G : SimpleGraph V) (u : V → ℝ)
    (hu : ∀ i, 0 < u i) (hu' : ∀ i, u i ≤ 1.05) {C K : ℝ}
    (hC : 0 ≤ C) (hK : 0 ≤ K) (hl : ClassicalLSI G u C)
    (F : State G → ℝ) (hf : Lipschitz G F K) :
    Centered (hardCore G u) (fun X => F X - mean (hardCore G u) F) (4*C*K) := by
  have hp := hc_prob G u (fun i => (hu i).le)
  have h (t : ℝ) : phiEnt (hardCore G u) (fun X => exp (t*F X)) ≤
      2*C*K*t^2*Z (hardCore G u) F t := by
    have hh := (hl (fun X => exp (t*F X/2))).trans
      (mul_le_mul_of_nonneg_left (exp_energy G u F hu hu' hf t) hC)
    have he (X) : exp (t*F X/2)^2 = exp (t*F X) := by
      rw [sq,← exp_add];congr 1;ring
    simp only [he] at hh
    unfold Z
    exact hh.trans_eq (by ring)
  intro t
  exact (mgf _ F hp (by positivity) h t).trans_eq (by ring)
end
end Transition.Herbst
#print axioms Transition.Herbst.transport_split
#print axioms Transition.Herbst.subgauss