import Transition.SmallActivityYoung
import Transition.SmallActivityLost
namespace Transition.Amp
open P8Hardcore Finset Real
noncomputable section
open Classical
set_option maxHeartbeats 800000
open Local
variable {n : ℕ} (G : Graph n) (u : Fin n → ℝ) (g : Field G) (W : ℝ)
open Part
variable (A : Finset (Fin n)) (L : Fin n → Fin n) (X : State G)

variable (R : ℕ) (α : ℝ) (k : ℤ)

def err (L : Finset (Fin n) → Fin n → Fin n) (X : State G) :=
  crossTotal G u (band G u g W k) (marks G u g W R α k X) (L (marks G u g W R α k X)) X

theorem pointK_mean : mean (hardCore G u) (pointK G u g) = K G u g :=
  (state_sum G u (polar G u g g)).symm

theorem mean_marks :
    mean (hardCore G u) (fun Y => ∑ i ∈ marks G u g W R α k Y,
      u i * (band G u g W k i Y)^2) =
    E G u (band G u g W k) - mean (hardCore G u) (lost G u g W R α k) := by
  rw [eq_sub_iff_add_eq,state_E,mean,mean,mean,← sum_add_distrib]
  exact sum_congr rfl fun Y _ => by rw [← mul_add,lost_marked]; rfl

def Inside (d : ℕ) (a γ : ℝ) : Prop :=
  ∀ m : ℕ, ∀ J : Graph m, DegreeLE J d →
      ∀ v : Fin m → ℝ, (∀ i, a ≤ v i ∧ v i ≤ 1.05) →
      ∀ f h : Field J, Legal J h → ∀ b : ℝ,
      ∀ (q t T : ℕ), 2*t ≤ T → ∀ ϵ z : ℝ, ∀ O : Oracle q m, Valid J O t ϵ z →
      (∀ i, SingleCycle (J.comap (fun j : ↥(ball J T i) => j.val))) →
      ∀ σ : Seed q m,
      γ * mean (hardCore J v) (fun X => ∑ i ∈ marked J v f b T X, v i * (h i X)^2) ≤
      mean (hardCore J v) (fun X => ∑ B, marking J σ v f b O T B X * kInside J B v h X)

theorem seed_bound {d q r : ℕ} {η ζ a γ τ : ℝ} {O : Oracle q n}
    (hd : DegreeLE G d) (ha : 0 < a) (hu : ∀ i, a ≤ u i ∧ u i ≤ 1.05)
    (hg : Legal G g) (ht : 0 < τ) (ho : Valid G O r η ζ)
    (hr : 2*r ≤ R) (hb : ∀ i, SingleCycle (G.comap (fun j : ↥(ball G R i) => j.val)))
    (hi : Inside d a γ) (σ : Seed q n) :
    γ * E G u (band G u g W k) ≤
      K G u (band G u g W k) + 1.05*d*τ * E G u (band G u g W k) +
      (γ+1.05*d*τ⁻¹) * mean (hardCore G u) (lost G u g W R α k) +
      mean (hardCore G u) (err G u g W R α k (O σ)) := by
  have hp (i) := ha.trans_le (hu i).1
  have hh := hi _ G hd _ hu g _ (band_legal G u g W hg k) (α*level W k^2)
    q r R hr η ζ O ho hb σ
  let h := band G u g W k
  let M := marks G u g W R α k
  let μ := hardCore G u
  change γ * mean (hardCore G u) (fun Y => ∑ i ∈ marks G u g W R α k Y,
      u i * (band G u g W k i Y)^2) ≤
      mean μ (fun X => blockK G u h (M X) (O σ (M X)) X) at hh
  rw [mean_marks] at hh
  have hz : mean μ (fun X => blockK G u h (M X) (O σ (M X)) X) ≤
      mean μ (pointK G u h) + mean μ (err G u g W R α k (O σ)) +
      1.05*d*(τ * mean μ (Q G u h) + τ⁻¹ * mean μ (lost G u g W R α k)) := by
    unfold mean
    rw [mul_sum,mul_sum,← sum_add_distrib,← sum_add_distrib,mul_sum,← sum_add_distrib]
    refine sum_le_sum fun X _ => ?_
    have ho' := mul_le_mul_of_nonneg_left
      (outside_bound G u h (M X) (O σ (M X)) X hd hp (fun i => (hu i).2) ht)
      (hardCore_pos G u hp X).le
    refine ho'.trans_eq ?_
    change μ X * (pointK G u h X + err G u g W R α k (O σ) X +
      1.05*d*(τ * Q G u h X + τ⁻¹ * lost G u g W R α k X)) = _
    ring
  have hm := hh.trans hz
  unfold μ h at hm
  rw [pointK_mean,← state_E] at hm
  linarith
end
end Transition.Amp
#print axioms Transition.Amp.seed_bound
