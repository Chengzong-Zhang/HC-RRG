import Transition.RayleighMinimum
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.LocalExtr.Basic

namespace Transition
noncomputable section
open Classical P8Hardcore Filter
open scoped Topology
variable {S : Type} [Fintype S]

def centeredAt (μ f : S → ℝ) (x : S) := f x - mean μ f

theorem mean_centered (μ f : S → ℝ) (hμ : IsProbability μ) :
    mean μ (centeredAt μ f) = 0 := by
  simp only [mean,centeredAt,mul_sub,Finset.sum_sub_distrib,
    ← Finset.sum_mul,hμ.2,one_mul,sub_self]

theorem mean_affine (μ f g : S → ℝ) (s : ℝ) :
    mean μ (fun x => f x + s*g x) = mean μ f + s*mean μ g := by
  simp only [mean,mul_add,mul_left_comm (μ _),Finset.sum_add_distrib,← Finset.mul_sum]

theorem step_affine (P : S → S → ℝ) (f g : S → ℝ) (s : ℝ) (x : S) :
    step P (fun y => f y+s*g y) x = step P f x+s*step P g x := by
  simp only [step,mul_add,mul_left_comm (P x _),Finset.sum_add_distrib,← Finset.mul_sum]

theorem variation_dirichlet (μ : S → ℝ) (P : S → S → ℝ) (hP : IsReversible μ P) (f g : S → ℝ) :
    HasDerivAt (fun s : ℝ => dirichlet μ P (fun x => f x+s*g x))
      (2 * mean μ (fun x => g x*(f x-step P f x))) 0 := by
  have he (s : ℝ) : dirichlet μ P (fun x => f x+s*g x) =
      dirichlet μ P f + s*(2*mean μ (fun x => g x*(f x-step P f x))) +
        s^2*dirichlet μ P g := by
    have hswap := inner_step_swap hP f g
    unfold dirichlet
    simp only [step_affine]
    have hp (x : S) :
        (f x+s*g x)*(f x+s*g x-(step P f x+s*step P g x)) =
          f x*(f x-step P f x)+
          s*(f x*(g x-step P g x)+g x*(f x-step P f x))+
          s^2*(g x*(g x-step P g x)) := by ring
    have hs : mean μ (fun x => f x*(g x-step P g x)) =
        mean μ (fun x => g x*(f x-step P f x)) := by
      simp only [mean,mul_sub,Finset.sum_sub_distrib] at hswap ⊢
      rw [show (∑ x, μ x * (step P f x*g x)) = ∑ x, μ x*(g x*step P f x) by
        simp only [mul_comm (step P f _)]] at hswap
      linarith only [hswap,show (∑ x, μ x*(f x*g x)) = ∑ x, μ x*(g x*f x) by
        simp only [mul_comm (f _)]]
    simp only [hp,mean,mul_add,mul_left_comm (μ _),Finset.sum_add_distrib,← Finset.mul_sum] at *
    linarith only [congrArg (s * ·) hs]
  simp_rw [he]
  convert (((hasDerivAt_id' (0:ℝ)).mul_const
    (2 * mean μ (fun x => g x*(f x-step P f x)))).const_add
    (dirichlet μ P f)).add (((hasDerivAt_id' (0:ℝ)).pow 2).mul_const (dirichlet μ P g)) using 1
  simp

theorem variation_variance (μ f g : S → ℝ) (hμ : IsProbability μ) (hf : mean μ f = 0) :
    HasDerivAt (fun s : ℝ => variance μ (fun x => f x+s*g x))
      (2 * mean μ (fun x => g x * f x)) 0 := by
  have he (s : ℝ) : variance μ (fun x => f x+s*g x) =
      variance μ f + s*(2*mean μ (fun x => g x*f x)) + s^2 * variance μ g := by
    have hz := congrArg (fun a : ℝ => mean μ g * a) hf
    simp only [mul_zero] at hz
    have hp (x : S) : (f x+s*g x-s*mean μ g)^2 =
        (f x)^2 + 2*s*(g x*f x) - 2*s*mean μ g*f x + s^2*(g x-mean μ g)^2 := by ring
    simp only [variance,mean_affine,hf,zero_add,sub_zero,hp]
    simp only [mean,mul_add,mul_sub,
      mul_left_comm (μ _),Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.mul_sum] at hz ⊢
    linarith only [congrArg (fun a : ℝ => (2*s)*a) hz]
  simp_rw [he]
  convert (((hasDerivAt_id' (0:ℝ)).mul_const (2 * mean μ (fun x => g x*f x))).const_add
    (variance μ f)).add (((hasDerivAt_id' (0:ℝ)).pow 2).mul_const (variance μ g)) using 1
  simp

theorem minimizer_eigen {μ : S → ℝ} {P : S → S → ℝ} {γ : ℝ}
    (hpos : ∀ x, 0 < μ x) (hμ : IsProbability μ) (hP : IsReversible μ P)
    (hvar : ∀ g, γ * variance μ g ≤ dirichlet μ P g)
    {f : S → ℝ} (hf : mean μ f = 0) (he : γ * variance μ f = dirichlet μ P f) :
    ∀ x, step P f x = (1-γ)*f x := by
  intro x
  let g (y : S) : ℝ := if y = x then 1 else 0
  let H (s : ℝ) := dirichlet μ P (fun y => f y+s*g y) -
    γ * variance μ (fun y => f y+s*g y)
  have hH : IsLocalMin H 0 := by
    apply Eventually.of_forall
    intro s
    have h := hvar (fun y => f y+s*g y)
    have hzero : H 0 = 0 := by simp only [H,zero_mul,add_zero,he,sub_self]
    rw [hzero]
    exact sub_nonneg.mpr h
  have hd := hH.hasDerivAt_eq_zero
    ((variation_dirichlet μ P hP f g).sub ((variation_variance μ f g hμ hf).const_mul γ))
  have hp (W : S → ℝ) : mean μ (fun y => g y*W y) = μ x * W x := by
    unfold mean
    rw [Finset.sum_eq_single x]
    · simp [g]
    · exact fun y _ h => by simp [g,h]
    · simp
  rw [hp _,hp _] at hd
  have hm : μ x * (step P f x - (1-γ)*f x) = 0 := by linarith only [hd]
  exact sub_eq_zero.mp ((mul_eq_zero.mp hm).resolve_left (hpos x).ne')

end
end Transition
