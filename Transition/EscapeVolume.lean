import Transition.CandidateMean
import Transition.ExposureScale

namespace Transition.EscapeMarks
noncomputable section
open Real Finset Classical
variable {n d : ℕ}

theorem long_vacancy (hd : 0 < d) (hL : 1 ≤ L d) (hdL : 3*L d/d ≤ 0.0007)
    {a : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 0.02*L d) :
    exp (-a-12*L d^2/d) ≤ P8Hardcore.Pairing.vacancyFraction d (a/d) := by
  let x := a/(d:ℝ)
  let p := x/(1-x)
  have hdp : (0:ℝ) < d := by positivity
  have hx : 0 ≤ x := div_nonneg ha hdp.le
  have hxd : (d:ℝ)*x = a := by dsimp [x]; field_simp
  have hxx : x ≤ 0.0001 := (div_le_iff₀ hdp).mpr (by
    linarith only [ha',(div_le_iff₀ hdp).mp hdL,hL])
  have h₀ : 0 < 1-x := by linarith
  have hp : 0 ≤ p := div_nonneg hx h₀.le
  have hp₂ : p ≤ 2*x := by
    apply (div_le_iff₀ h₀).mpr
    have h := mul_le_mul_of_nonneg_right hxx hx
    nlinarith only [h,hx]
  have hp' : p ≤ 0.001 := by linarith
  have hdiff : p-x = x*p := by dsimp only [p]; field_simp; ring
  have hbound : x+2*x^2+(d:ℝ)*(p-x+2*p^2) ≤ 12*L d^2/d := by
    have hpx : p-x+2*p^2 ≤ 10*x^2 := by
      linarith only [hdiff,mul_le_mul_of_nonneg_left hp₂ hx,pow_le_pow_left₀ hp hp₂ 2]
    have hx₂ : x+2*x^2 ≤ 2*x := by linarith only [mul_le_mul_of_nonneg_right hxx hx,hx]
    have hx₁ : x ≤ L d^2/d := (div_le_div_of_nonneg_right
      (by nlinarith only [ha',hL] : a ≤ L d^2) hdp.le)
    have hx₃ : (d:ℝ)*x^2 ≤ L d^2/d := by
      rw [show (d:ℝ)*x^2 = a^2/d by dsimp [x]; field_simp; ring]
      exact div_le_div_of_nonneg_right (pow_le_pow_left₀ ha (by linarith) _) hdp.le
    rw [show 12*L d^2/d = 12*(L d^2/d) by ring]
    linarith only [hx₂,hx₁,hx₃,mul_le_mul_of_nonneg_left hpx hdp.le]
  have he : (1-2*x)/(1-x) = 1-p := by dsimp only [p]; field_simp; ring
  have hpp : 0 < 1-p := by linarith
  change exp (-a-12*L d^2/d) ≤ (1-x)*((1-2*x)/(1-x))^d
  rw [he,← Real.log_le_log_iff (exp_pos _) (mul_pos h₀ (pow_pos hpp _)),
    Real.log_exp,Real.log_mul h₀.ne' (pow_ne_zero _ hpp.ne'),Real.log_pow]
  have h₁ := (insertion_mean_log_bounds hx (show x ≤ 0.001 by linarith)
    (show 0 ≤ (1:ℝ) by norm_num) le_rfl).1
  have h₂ := (insertion_mean_log_bounds hp hp' (show 0 ≤ (1:ℝ) by norm_num) le_rfl).1
  simp only [one_mul] at h₁ h₂
  linarith only [hbound,h₁,mul_le_mul_of_nonneg_left h₂ hdp.le,hxd]

def volume (B : Finset (Fin n)) (d : ℕ) :=
  (n:ℝ)*P8Hardcore.Pairing.vacancyFraction d (B.card/n)

theorem volume_lower (B : Finset (Fin n)) (hn : 0 < n) (hd : 0 < d)
    (hL : 1 ≤ L d) (hdL : 3*L d/d ≤ 0.0007) (hB : (B.card:ℝ) ≤ 0.02*L d*N n d)
    {ζ : ℝ} (hζ : 12*L d^2/d ≤ ζ) :
    (1-ζ)*((n:ℝ)*exp (-(B.card:ℝ)/N n d)) ≤ volume B d := by
  have hN : 0 < N n d := by unfold N; positivity
  let a := (B.card:ℝ)/N n d
  have ha : 0 ≤ a := by unfold a; positivity
  have h := long_vacancy hd hL hdL ha ((div_le_iff₀ hN).mpr hB)
  rw [show a/d = (B.card:ℝ)/n by unfold a N; field_simp; ring,sub_eq_add_neg,exp_add] at h
  rw [neg_div,mul_comm (1-ζ),mul_assoc]
  exact mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left
    (show 1-ζ ≤ exp (-(12*L d^2/d)) by linarith [add_one_le_exp (-(12*L d^2/d))])
      (exp_nonneg (-a))).trans h) (Nat.cast_nonneg _)

theorem long_candidates (S B : Finset (Fin n)) (p : Pairing n d) {ζ : ℝ}
    (hζ : 0 ≤ ζ) (hζ' : ζ ≤ 0.1)
    (hvol : (1-ζ)*((n:ℝ)*exp (-(B.card:ℝ)/N n d)) ≤ volume B d)
    (hS : (S.card:ℝ) ≤ ζ*((n:ℝ)*exp (-(B.card:ℝ)/N n d)))
    (hg : firstGood B true ζ (observe S B true p)) :
    (1-3*ζ)*((n:ℝ)*exp (-(B.card:ℝ)/N n d)) ≤ (candidateVertices S B true p).card := by
  have hgraph : (untouched B (observe S B true p)).card ≤
      (candidateVertices S B true p).card + (S.card:ℝ) := by
    exact_mod_cast (Nat.sub_le_iff_le_add.mp (candidate_card_ge_untouched_sub S B p))
  have h := (mul_le_mul_of_nonneg_left hvol
    (by linarith : 0 ≤ 1-ζ)).trans ((hg rfl).trans hgraph)
  linarith only [h,hS,mul_nonneg (sq_nonneg ζ)
    (by positivity : 0 ≤ (n:ℝ)*exp (-(B.card:ℝ)/N n d))]

end
end Transition.EscapeMarks
#print axioms Transition.EscapeMarks.volume_lower
#print axioms Transition.EscapeMarks.long_candidates
