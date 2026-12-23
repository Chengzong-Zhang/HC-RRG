import Transition.SmallActivityAvg
import Transition.SmallActivityIMS
import Transition.SmallActivityLarge
import Transition.SmallActivityAbsorb
namespace Transition.Amp
open P8Hardcore Finset Real
noncomputable section
open Classical
set_option maxHeartbeats 800000
open Local
variable {n : ℕ} (G : Graph n) (u : Fin n → ℝ) (g : Field G) (W : ℝ)

open Part

def Tail (d : ℕ) (a L : ℝ) : Prop :=
  ∀ n : ℕ, ∀ G : Graph n, DegreeLE G d →
      ∀ u : Fin n → ℝ, (∀ i, a ≤ u i ∧ u i ≤ 1.05) →
      ∀ g : Field G, Legal G g → ∀ B : Fin n → Finset (Fin n),
      (∀ i, SingleCycle (G.comap (fun j : ↥(B i) => j.val))) →
      ∀ α : ℝ, 0 < α → α < exp (-1) →
      tailMass G u g B α ≤ L/(log (1/α)-1) * (E G u g + H G u g)

theorem support_bound {d q r R : ℕ} {η ζ a γ τ size L α : ℝ} {O : Oracle q n}
    (hd : DegreeLE G d) (hp : 0 < d) (ha : 0 < a) (hu : ∀ i, a ≤ u i ∧ u i ≤ 1.05)
    (hg : Legal G g) (hγ : 0 < γ) (hl : 0 < L) (hq : 0 < q)
    (ho : Valid G O r η ζ) (hs : SparseTo G η size) (hsup : Supported G g (ζ/d * size))
    (hr : 2*r ≤ R) (hb : ∀ i, SingleCycle (G.comap (fun j : ↥(ball G R i) => j.val)))
    (hi : Inside d a γ) (ht : Tail d a L) (par : Parameters d γ L τ W α ζ) :
    γ/2 * E G u g ≤ K G u g := by
  have hu0 (i) := ha.trans_le (hu i).1
  have hu1 (i) := (hu i).2
  have hw : 0 < W := zero_lt_one.trans_le par.w
  have h1 := sum_le_sum (s:=active G u g W) (fun k _ =>
    band_bound G u g W R α k hd hp ha hu hg par.t hw par.z hq ho hs hsup hr hb hi)
  simp only [sum_add_distrib,← mul_sum,band_E] at h1
  have h2 := (df_ims G u g W hd hu0 hu1).2
  have h3 := (all_lost G u g W R α hw hu0 par.a).trans
    (ht _ G hd u hu g hg _ hb α par.a par.a')
  have h4 := mean_marked G u g W R α hw par.a hu0 (active G u g W)
  have hc : 0 ≤ ∑ k ∈ active G u g W, mean (hardCore G u) (fee G u g W R α k) :=
    sum_nonneg fun k _ => sum_nonneg fun X _ => mul_nonneg (hardCore_pos G u hu0 X).le
      (by unfold fee; positivity)
  exact absorb par hγ hl (E_nonnegative G u g hu0) hc
    (lower_bound G u g hd hu0 hu1) h1 h2 h3 h4
end
end Transition.Amp
#print axioms Transition.Amp.support_bound
