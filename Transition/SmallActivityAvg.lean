import Transition.SmallActivityCross
import Transition.SmallActivitySeed
import Transition.SmallActivityParameters
namespace Transition.Amp
open P8Hardcore Finset Real
noncomputable section
open Classical
set_option maxHeartbeats 800000
open Local
variable {n : ℕ} (G : Graph n) (u : Fin n → ℝ) (g : Field G) (W : ℝ)

open Part
variable (R : ℕ) (α : ℝ) (k : ℤ)
def fee (X : State G) := level W k ^ 2 * (marks G u g W R α k X).card

theorem seed_mean {d q r : ℕ} {η ζ size : ℝ} {O : Oracle q n}
    (hd : DegreeLE G d) (hp : 0 < d) (hu : ∀ i, 0 < u i) (hu' : ∀ i, u i ≤ 1.05)
    (hw : 0 < W) (hz : 0 < ζ) (ho : Valid G O r η ζ) (hs : SparseTo G η size)
    (hb : Supported G g (ζ/d * size)) :
    (∑ σ, mean (hardCore G u) (err G u g W R α k (O σ))) ≤
      crossFactor ζ W * mean (hardCore G u) (fee G u g W R α k) * Fintype.card (Seed q n) := by
  unfold mean
  rw [sum_comm,mul_sum,sum_mul]
  refine sum_le_sum fun X _ => ?_
  rw [← mul_sum,mul_left_comm (crossFactor ζ W),mul_assoc]
  exact mul_le_mul_of_nonneg_left (cross_random G u g W _ X hd hp hu hu' hw hz ho hs hb k)
    (hardCore_pos G u hu X).le

theorem band_bound {d q r : ℕ} {η ζ a γ τ size : ℝ} {O : Oracle q n}
    (hd : DegreeLE G d) (hp : 0 < d) (ha : 0 < a) (hu : ∀ i, a ≤ u i ∧ u i ≤ 1.05)
    (hg : Legal G g) (ht : 0 < τ) (hw : 0 < W) (hz : 0 < ζ) (hq : 0 < q)
    (ho : Valid G O r η ζ) (hs : SparseTo G η size) (hsup : Supported G g (ζ/d * size))
    (hr : 2*r ≤ R) (hb : ∀ i, SingleCycle (G.comap (fun j : ↥(ball G R i) => j.val)))
    (hi : Inside d a γ) :
    γ * E G u (band G u g W k) ≤
      K G u (band G u g W k) + 1.05*d*τ * E G u (band G u g W k) +
      lostFactor d γ τ * mean (hardCore G u) (lost G u g W R α k) +
      crossFactor ζ W * mean (hardCore G u) (fee G u g W R α k) := by
  letI : NeZero q := ⟨hq.ne'⟩
  have hm := seed_mean G u g W R α k hd hp (fun i => ha.trans_le (hu i).1) (fun i => (hu i).2)
    hw hz ho hs hsup
  have hb' := sum_le_sum (s:=univ) fun σ _ =>
    seed_bound G u g W R α k hd ha hu hg ht ho hr hb hi σ
  rw [sum_add_distrib,sum_const,sum_const,card_univ,nsmul_eq_mul,nsmul_eq_mul] at hb'
  refine le_of_mul_le_mul_left ?_ (show 0 < (Fintype.card (Seed q n):ℝ) by positivity)
  exact hb'.trans ((add_le_add le_rfl hm).trans_eq (by unfold lostFactor; ring))
end
end Transition.Amp
#print axioms Transition.Amp.band_bound
