import Transition.SmallActivityTruncOutside
import Transition.SmallActivityAngularIMS
import Transition.SmallActivityAvg
import Transition.SmallActivityTruncIMS
import Transition.SmallActivityTruncTail
import Transition.SmallActivitySemantic81
namespace Transition.Trunc
open P8Hardcore Finset Real Part Amp Local
noncomputable section
open Classical
set_option maxHeartbeats 800000
variable {n : ℕ} (G : Graph n) (u : Fin n → ℝ) (g : Field G) (W : ℝ) (R : ℕ) (α : ℝ) (k : ℤ)

theorem seed_bound {d q r : ℕ} {η ζ a γ τ : ℝ} {O : Oracle q n}
    (hd : DegreeLE G d) (ha : 0 < a) (hu : ∀ i, a ≤ u i ∧ u i ≤ 1.05)
    (hg : Legal G g) (ht : 0 < τ) (ho : Valid G O r η ζ)
    (hr : 2*r ≤ R) (hb : ∀ i, SingleCycle (G.comap (fun j : ↥(ball G R i) => j.val)))
    (hi : Inside d a γ) (σ : Seed q n) :
    γ * E G u (band G u g W k) ≤
      Kt G u (band G u g W k) R + 1.05*d*τ * E G u (band G u g W k) +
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
      mean μ (point G u h R) + mean μ (err G u g W R α k (O σ)) +
      1.05*d*(τ * mean μ (Q G u h) + τ⁻¹ * mean μ (lost G u g W R α k)) := by
    unfold mean
    rw [mul_sum,mul_sum,← sum_add_distrib,← sum_add_distrib,mul_sum,← sum_add_distrib]
    refine sum_le_sum fun X _ => ?_
    have ho' := mul_le_mul_of_nonneg_left
      (Trunc.outside_bound G u h R (M X) (O σ (M X)) X
        (fun i j ht' => (ho.1 σ (M X) i j ht'.1 ht'.2.1 ht'.2.2).mono (by omega)) hd hp (fun i => (hu i).2) ht)
      (hardCore_pos G u hp X).le
    refine ho'.trans_eq ?_
    change μ X * (point G u h R X + err G u g W R α k (O σ) X +
      1.05*d*(τ * Q G u h X + τ⁻¹ * lost G u g W R α k X)) = _
    ring
  have hm := hh.trans hz
  unfold μ h at hm
  rw [point_mean,← state_E] at hm
  linarith

theorem band_bound {d q r : ℕ} {η ζ a γ τ size : ℝ} {O : Oracle q n}
    (hd : DegreeLE G d) (hp : 0 < d) (ha : 0 < a) (hu : ∀ i, a ≤ u i ∧ u i ≤ 1.05)
    (hg : Legal G g) (ht : 0 < τ) (hw : 0 < W) (hz : 0 < ζ) (hq : 0 < q)
    (ho : Valid G O r η ζ) (hs : SparseTo G η size) (hsup : Supported G g (ζ/d * size))
    (hr : 2*r ≤ R) (hb : ∀ i, SingleCycle (G.comap (fun j : ↥(ball G R i) => j.val)))
    (hi : Inside d a γ) :
    γ * E G u (band G u g W k) ≤
      Kt G u (band G u g W k) R + 1.05*d*τ * E G u (band G u g W k) +
      lostFactor d γ τ * mean (hardCore G u) (lost G u g W R α k) +
      crossFactor ζ W * mean (hardCore G u) (fee G u g W R α k) := by
  letI : NeZero q := ⟨hq.ne'⟩
  have hm := seed_mean G u g W R α k hd hp (fun i => ha.trans_le (hu i).1) (fun i => (hu i).2)
    hw hz ho hs hsup
  have hb' := sum_le_sum (s:=univ) fun σ _ =>
    Trunc.seed_bound G u g W R α k hd ha hu hg ht ho hr hb hi σ
  rw [sum_add_distrib,sum_const,sum_const,card_univ,nsmul_eq_mul,nsmul_eq_mul] at hb'
  refine le_of_mul_le_mul_left ?_ (show 0 < (Fintype.card (Seed q n):ℝ) by positivity)
  exact hb'.trans ((add_le_add le_rfl hm).trans_eq (by unfold lostFactor; ring))
end
end Transition.Trunc
#print axioms Transition.Trunc.band_bound

namespace Transition.Trunc
open P8Hardcore Finset Real Part Amp Local
noncomputable section
open Classical
set_option maxHeartbeats 800000
variable {n : ℕ} (G : Graph n) (u : Fin n → ℝ) (g : Field G) (W : ℝ)

theorem support_bound {d q r R : ℕ} {η ζ a γ τ size L α : ℝ} {O : Oracle q n}
    (hd : DegreeLE G d) (hp : 0 < d) (ha : 0 < a) (hu : ∀ i, a ≤ u i ∧ u i ≤ 1.05)
    (hg : Legal G g) (hγ : 0 < γ) (hl : 0 < L) (hq : 0 < q)
    (ho : Valid G O r η ζ) (hs : SparseTo G η size) (hsup : Supported G g (ζ/d * size))
    (hr : 2*r ≤ R) (hr' : 1 ≤ R) (hb : ∀ i, SingleCycle (G.comap (fun j : ↥(ball G R i) => j.val)))
    (hi : Inside d a γ) (ht : Trunc.Tail d a L) (par : Parameters d γ L τ W α ζ) :
    γ/2 * E G u g ≤ Kt G u g R := by
  have hu0 (i) := ha.trans_le (hu i).1
  have hu1 (i) := (hu i).2
  have hw : 0 < W := zero_lt_one.trans_le par.w
  have h1 := sum_le_sum (s:=active G u g W) (fun k _ =>
    Trunc.band_bound G u g W R α k hd hp ha hu hg par.t hw par.z hq ho hs hsup hr hb hi)
  simp only [sum_add_distrib,← mul_sum,band_E] at h1
  have h2 := (Trunc.df_ims G u g R W hd hu0 hu1).2
  have h3 := (all_lost G u g W R α hw hu0 par.a).trans
    (ht _ G hd u hu g hg R hb α par.a par.a')
  have h4 := mean_marked G u g W R α hw par.a hu0 (active G u g W)
  have hc : 0 ≤ ∑ k ∈ active G u g W, mean (hardCore G u) (fee G u g W R α k) :=
    sum_nonneg fun k _ => sum_nonneg fun X _ => mul_nonneg (hardCore_pos G u hu0 X).le
      (by unfold fee; positivity)
  exact absorb par hγ hl (E_nonnegative G u g hu0) hc
    (lower G u g R hd hu0 hu1 hr') h1 h2 h3 h4

theorem monotone_K (hu : ∀ i, 0 < u i) {R T : ℕ} (hr : 1 ≤ R) (ht : R ≤ T) :
    Kt G u g R ≤ Kt G u g T := by
  rw [Kt_eq G u g R hr,Kt_eq G u g T (hr.trans ht)]
  refine add_le_add le_rfl ?_
  unfold Ht fieldSum
  refine sum_le_sum fun i _ => sum_le_sum fun j _ => sum_le_sum fun X _ => ?_
  apply mul_le_mul_of_nonneg_left _ (hardCore_pos G u hu X).le
  dsimp only
  by_cases hc : Close G R i j
  · rw [hAt,if_pos hc,hAt,if_pos (hc.mono ht)]
  rw [hAt,if_neg hc]
  exact hAt_nn G u g T hu i j X

theorem full (hu : ∀ i, 0 < u i) {R : ℕ} (hr : 1 ≤ R) :
    Kt G u g R ≤ K G u g := by
  rw [Kt_eq G u g R hr]
  have hh : Ht G u g R ≤ H G u g := by
    unfold Ht fieldSum H mean
    refine sum_le_sum fun i _ => sum_le_sum fun j _ => sum_le_sum fun X _ => ?_
    apply mul_le_mul_of_nonneg_left _ (hardCore_pos G u hu X).le
    dsimp only [hAt]
    split
    · exact le_rfl
    exact diff_nonneg G u g hu i j X
  linarith
end
end Transition.Trunc
#print axioms Transition.Trunc.support_bound

namespace Transition
open P8Hardcore Finset Local Part Amp Trunc
noncomputable section
open Classical
set_option maxHeartbeats 800000

def SparseTruncated {m : ℕ} (G : Graph m) (R : ℕ) (a c B : ℝ) : Prop :=
  ∀ u : Fin m → ℝ, (∀ i, a ≤ u i ∧ u i ≤ 1.05) →
  ∀ g : Field G, Legal G g → Supported G g B →
    (∀ T ≥ R, c * E G u g ≤ K G u g - H G u g + Ht G u g T) ∧ c * E G u g ≤ K G u g

/-- Section 12.1. All finite truncations above the radius, and infinity, with
one choice of radius and excess. The support cutoff always uses the host size. -/
def SparseSupportTruncated : Prop :=
  ∀ d : ℕ, 3 ≤ d → ∀ a : ℝ, 0 < a → a ≤ 1 →
    ∃ (c η : ℝ) (R : ℕ), 0 < c ∧ 0 < η ∧ 2 ≤ R ∧
      ∀ ρ : ℝ, 0 < ρ → ∃ δ : ℝ, 0 < δ ∧ ∀ n : ℕ, ∀ G : Graph n,
      DegreeLE G d → Balls G R → SparseTo G η (ρ*n) →
      SparseTruncated G R a c (δ*n) ∧
        ∀ (m : ℕ) (f : Fin m → Fin n), Function.Injective f →
          SparseTruncated (G.comap f) R a c (δ*n)

theorem sparseSupportTruncated_proved : SparseSupportTruncated := by
  intro d hd a ha ha'
  obtain ⟨γ,hγ,hi⟩ := df_inside hd ha ha'
  obtain ⟨L,hl,ht⟩ := Trunc.tail hd ha ha'
  obtain ⟨τ,W,α,ζ,par⟩ := parameters hd hγ hl
  obtain ⟨η,q,r,hη,hq,hpart⟩ := lemma101_proved d hd ζ par.z
  let R := 3*r+3
  have hd0 : 0 < d := by omega
  refine ⟨γ/2,η,R,by positivity,hη,by unfold R; omega,?_⟩
  intro ρ hρ
  refine ⟨ζ/d*ρ,by have := par.z; positivity,?_⟩
  intro n G hG hb hs
  have hh (m) (J : Graph m) (hJ : DegreeLE J d) (hB : Balls J R)
      (hS : SparseTo J η (ρ*n)) : SparseTruncated J R a (γ/2) (ζ/d*ρ*n) := by
    obtain ⟨O,hO⟩ := hpart m J hJ
    intro u hu g hg hsup
    rw [mul_assoc (ζ/d)] at hsup
    have hr : 1 ≤ R := by unfold R; omega
    have h0 := Trunc.support_bound J u g W hJ hd0 ha hu hg hγ hl hq hO hS hsup
      (show 2*r ≤ R by unfold R; omega) hr hB hi ht par
    have hp (i) := ha.trans_le (hu i).1
    refine ⟨fun T hT => ?_,h0.trans (Trunc.full J u g hp hr)⟩
    rw [← Kt_eq J u g T (hr.trans hT)]
    exact h0.trans (Trunc.monotone_K J u g hp hr hT)
  exact ⟨hh n G hG hb hs,fun m f hf => hh m (G.comap f)
    (degree_comap G f hf hG) (balls_inherit G f hf hb) (sparse_inherit G f hf hs)⟩
end
end Transition
#print axioms Transition.sparseSupportTruncated_proved

namespace Transition.Angle
open P8Hardcore Finset Real Amp Local
noncomputable section
open Classical
set_option maxHeartbeats 800000

/-- The final finite-dimensional reduction in the compactness proof:
the error depends on I even if the radial Dirichlet cost is large. -/
theorem spread_reduction {n d R : ℕ} (G : Graph n) (u : Fin n → ℝ) (g : Field G)
    {δ B W a c : ℝ} (hd : DegreeLE G d) (ha : 0 < a) (hu : ∀ i, a ≤ u i ∧ u i ≤ 1.05)
    (hg : Legal G g) (hδ : 0 < δ) (hb : 1/√δ ≤ B) (hw : 1 ≤ W)
    (hs : SparseTruncated G R a c (δ*n)) :
    ∃ h : Field G, Legal G h ∧ E G u h ≤ E G u g ∧
      (∀ X i, mass G u h X i ≤ B^2*exp (2*W)*Q G u g X/n) ∧
      ∀ T : Option ℕ, (∀ r, T = some r → R ≤ r) →
        min c (1/4) * E G u g + (trunc G u h T - E G u h/4) ≤
          trunc G u g T + (π^2*(1+2.1*d)/W^2)*(I G u g + E G u g) := by
  have hu' (i) := ha.trans_le (hu i).1
  obtain ⟨h,l,hh,hl,hsup,hmax,he,hi⟩ := split_forms G u g hd hu' (fun i => (hu i).2) hg hδ hb hw
  have hl0 := E_nonnegative G u l hu'
  refine ⟨h,hh,by linarith,hmax,?_⟩
  intro T hT
  have hsp := hs u hu l hl hsup
  have hl' : c * E G u l ≤ trunc G u l T := by
    cases T with
    | none => exact hsp.2
    | some r => exact hsp.1 r (hT r rfl)
  refine le_trans ?_ (hi T)
  rw [← he,mul_add]
  linarith only [hl',mul_le_mul_of_nonneg_right (min_le_left c (1/4)) hl0,
    mul_le_mul_of_nonneg_right (min_le_right c (1/4)) (E_nonnegative G u h hu')]
end
end Transition.Angle
#print axioms Transition.Angle.spread_reduction
