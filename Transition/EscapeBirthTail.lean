import Transition.EscapePool
import Transition.EscapeStar

namespace Transition.EscapeMarks
noncomputable section
open Real Finset Classical Vacancy
variable {n d : ℕ} (S B : Finset (Fin n)) (p : Pairing n d)

def birth (D : Test d) (θ : ℝ) :=
  ∑ v ∈ candidateVertices S B true p,
    score (loss θ) (coeff D) (cut D) (partnerPalette S (pigment B p) none p v)

def birthMean (θ : ℝ) := (1-θ*poolMarkRate S B true p)^d

def birthRate (d : ℕ) (ζ : ℝ) := ζ^2/(2*exp (0.53*L d)*scoreVar (L d))

theorem pool_nonempty (hSB : Disjoint S B) (hn : 0 < n) (hd : 0 < d)
    (hL : 1 ≤ L d) (hdL : 3*L d/d ≤ 0.0007)
    (hS : (S.card:ℝ) ≤ 2*L d*N n d) (hB : (B.card:ℝ) ≤ 0.02*L d*N n d) :
    Nonempty (remainingPool S B true p) := by
  have hc := control S B p hd hn hL hSB hS hB
  have ht : 0 < 1-3*L d/d := by linarith
  exact Fintype.card_pos_iff.mp (Nat.cast_pos (α:=ℝ) |>.mp
    (lt_of_lt_of_le (by positivity) hc.lo))

theorem birthMean_pos (hSB : Disjoint S B) (hp : noInternalPairs S p)
    (hn : 0 < n) (hd : 0 < d) (hL : 1 ≤ L d) (hdL : 3*L d/d ≤ 0.0007)
    (hS : (S.card:ℝ) ≤ 2*L d*N n d) (hB : (B.card:ℝ) ≤ 0.02*L d*N n d)
    {θ : ℝ} (hθ' : θ ≤ 1) : 0 < birthMean S B p θ := by
  haveI := pool_nonempty S B p hSB hn hd hL hdL hS hB
  have hh := rate_control S B p hSB hn hd hL hdL hS hB
    (exposurePartnerMap S B true p hp ⟨p,rfl,hp⟩)
  have hz : 0 ≤ poolMarkRate S B true p := by unfold poolMarkRate; positivity
  exact pow_pos (by linarith [hh.1,mul_le_mul_of_nonneg_right hθ' hz] :
    0 < 1-θ*poolMarkRate S B true p) _

set_option maxHeartbeats 900000 in
theorem birth_tail (hSB : Disjoint S B) (hp : noInternalPairs S p)
    (hn : 0 < n) (hd : 0 < d) (hL : 1 ≤ L d) (hdL : 3*L d/d ≤ 0.0007)
    (hS : (S.card:ℝ) ≤ 2*L d*N n d) (hB : (B.card:ℝ) ≤ 0.02*L d*N n d)
    (D : Test d) {θ ζ : ℝ} (hθ : 0 ≤ θ) (hθ' : θ ≤ 21/41) (hz : 0 ≤ ζ) :
    (∑ q : ExposureAndIndependent S B true p, if
      birth S B q.val D θ ≤ (candidateVertices S B true p).card *
        (birthMean S B p θ * (stars S (pigment B p) D θ - 2*(L d)^2/d - ζ))
      then (1:ℝ) else 0) / Fintype.card (ExposureAndIndependent S B true p) ≤
      ((n:ℝ)*d+1)^(d+2) * exp (-(candidateVertices S B true p).card * birthRate d ζ) := by
  haveI := pool_nonempty S B p hSB hn hd hL hdL hS hB
  let μ := birthMean S B p θ
  let v := μ^2 * exp (0.53*L d) * scoreVar (L d)
  have ht : θ ≤ 1 := by linarith
  have hμ : 0 < μ := birthMean_pos S B p hSB hp hn hd hL hdL hS hB ht
  have hv : 0 < v := by unfold v scoreVar; positivity
  let y := μ * (stars S (pigment B p) D θ - 2*(L d)^2/d - ζ)
  have hh := exposure_lower S B p hp (pigment B p) none (score (loss θ) (coeff D) (cut D))
    (score_nonneg _ _ _ fun c => (loss_bounds hθ ht c).1)
    (y:=y) hv (mul_nonneg hμ.le hz) (fun e => by
      obtain ⟨h₁,h₂,_,h₃⟩ := rate_control S B p hSB hn hd hL hdL hS hB e
      have hp' := exposedLaw_prob S B p (pigment B p) none e
      constructor
      · have hs := score_second_bound _ hp' D hθ hθ' hL
          (by rw [rate_zero S B p hSB e]; exact h₁)
          (by rw [rate_zero S B p hSB e]; exact h₂) h₃
        rw [rate_zero S B p hSB e] at hs
        exact hs
      · have hs := star_mean S B p hSB hn hd hL hS D hθ ht e
        rw [rate_zero S B p hSB e] at hs
        unfold y
        rw [mul_sub]
        exact sub_le_sub hs le_rfl)
  refine le_trans (le_of_eq ?_) (hh.trans ?_)
  · apply congrArg (fun t : ℝ => t/Fintype.card (ExposureAndIndependent S B true p))
    apply sum_congr rfl
    intro q _
    unfold birth
    rw [pigment_exposure S B p q]
  · have hM : (Fintype.card (remainingPool S B true p):ℝ) ≤ (n:ℝ)*d := by
      exact_mod_cast (remainingPool_card_bounds S B true p hSB).2
    rw [show Fintype.card (Pigment d) = d+2 by simp [Pigment]]
    apply mul_le_mul (pow_le_pow_left₀ (add_nonneg (Nat.cast_nonneg _) zero_le_one)
      (add_le_add hM le_rfl) _) _ (exp_nonneg _) (by positivity)
    apply le_of_eq
    congr 1
    have hV : 0 < scoreVar (L d) := by unfold scoreVar; positivity
    unfold birthRate v
    field_simp
    <;> ring

end
end Transition.EscapeMarks
#print axioms Transition.EscapeMarks.birth_tail
