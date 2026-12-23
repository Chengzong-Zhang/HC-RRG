import Transition.ExposureScale
import Transition.GeometryExpansion

namespace Transition
noncomputable section
open Classical Real Filter

theorem short_variance_exponent {l ell s θ C : ℝ} (hl : 1 ≤ l) (hell : 0 ≤ ell)
    (he : ell ≤ l) (he₂ : ell^2 ≤ l) (hs : 0 ≤ s) (hs' : s ≤ 2*l-2*ell+2)
    (hθ : 0 ≤ θ) (hC : 0 ≤ C) (hθ' : θ ≤ 1/2+ell/l+C*(ell/l)^2) :
    θ^2*s ≤ l/2+3*ell/2+3+4*(C^2+3*C+1) := by
  let u := ell/l
  let A := C^2+3*C+1
  have hl' : 0 < l := by linarith
  have hu : 0 ≤ u := by dsimp [u]; positivity
  have hu' : u ≤ 1 := (div_le_one hl').mpr he
  have hL : u*l = ell := div_mul_cancel₀ _ hl'.ne'
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hu₂ : u^2*l ≤ 1 := by
    have he' : u^2*l = ell^2/l := by dsimp [u]; field_simp; ring
    exact he'.trans_le ((div_le_one hl').mpr he₂)
  have hu₂' : u^2 ≤ 1 := by simpa using pow_le_pow_left₀ hu hu' 2
  have hc : θ^2 ≤ 1/4+u+A*u^2 := by
    have hp := pow_le_pow_left₀ hθ hθ' 2
    change θ^2 ≤ (1/2+u+C*u^2)^2 at hp
    have h₁ : u^3 ≤ u^2 := by nlinarith only [mul_le_mul_of_nonneg_right hu' (sq_nonneg u)]
    have h₂ : u^4 ≤ u^2 := by nlinarith only [mul_le_mul_of_nonneg_right hu₂' (sq_nonneg u)]
    have h₃ := mul_le_mul_of_nonneg_right h₁ (show 0 ≤ 2*C by positivity)
    have h₄ := mul_le_mul_of_nonneg_right h₂ (sq_nonneg C)
    dsimp only [A]
    nlinarith only [hp,h₃,h₄]
  calc
    _ ≤ (1/4+u+A*u^2)*s := mul_le_mul_of_nonneg_right hc hs
    _ ≤ (1/4+u+A*u^2)*(2*l-2*ell+2) :=
      mul_le_mul_of_nonneg_left hs' (by positivity)
    _ ≤ _ := by
      change _ ≤ l/2+3*ell/2+3+4*A
      have h₁ := mul_nonneg hell hu
      have h₂ := mul_nonneg hell (mul_nonneg hA (sq_nonneg u))
      have h₃ := mul_le_mul_of_nonneg_left hu₂ hA
      have h₄ := mul_le_mul_of_nonneg_left hu₂' hA
      rw [mul_one] at h₃ h₄
      calc
        _ = l/2+3*ell/2+1/2+2*u+2*(A*(u^2*l))+2*(A*u^2)-
            2*(ell*u)-2*(ell*(A*u^2)) := by linear_combination 2*hL
        _ ≤ l/2+3*ell/2+1/2+2*1+2*A+2*A-2*0-2*0 := by gcongr
        _ ≤ _ := by linarith only

theorem fine_log_scales : ∀ᶠ d : ℕ in atTop, 1 ≤ L d ∧ 1 ≤ log (L d) ∧
    (log (L d))^2 ≤ L d ∧ 3013*log (L d) ≤ L d ∧
    power d (-0.1)*(L d)^2 ≤ 1 := by
  have h₁ : Tendsto (fun x : ℝ => (log x)^2/x) atTop (nhds 0) := by
    simpa only [one_mul,add_zero] using tendsto_pow_log_div_mul_add_atTop 1 0 2 one_ne_zero
  have h₂ : Tendsto (fun x : ℝ => log x/x) atTop (nhds 0) := by
    simpa only [one_mul,add_zero,pow_one] using tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
  have h₃ := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 2 0.1 (by norm_num)).comp geom_log
  filter_upwards [geom_log.eventually (eventually_ge_atTop (1:ℝ)),
    (tendsto_log_atTop.comp geom_log).eventually (eventually_ge_atTop (1:ℝ)),
    (h₁.comp geom_log).eventually (eventually_le_nhds (show (0:ℝ)<1 by norm_num)),
    (h₂.comp geom_log).eventually (eventually_le_nhds (show (0:ℝ)<1/3013 by norm_num)),
    h₃.eventually (eventually_le_nhds (show (0:ℝ)<1 by norm_num)),
    eventually_gt_atTop (0:ℕ)] with d hL hell hsq hsmall hD hd
  have hL' : 0 < L d := by linarith
  change log (L d)^2 / L d ≤ 1 at hsq
  change log (L d)/L d ≤ 1/3013 at hsmall
  change (L d)^(2:ℝ)*exp (-0.1*L d) ≤ 1 at hD
  rw [show (2:ℝ) = (2:ℕ) by norm_num,Real.rpow_natCast] at hD
  have hp : power d (-0.1) = exp (-0.1*L d) := by
    unfold power L
    rw [Real.rpow_def_of_pos (by positivity),mul_comm]
  refine ⟨hL,hell,(div_le_one hL').mp hsq,?_,by rw [hp,mul_comm]; exact hD⟩
  have ht := (div_le_iff₀ hL').mp hsmall
  linarith only [ht]

theorem fine_logistic : ∀ᶠ d : ℕ in atTop, ∀ s, Scale d s → ∀ (σ b₀ : ℝ),
    (σ = 1 ∧ Turn d s b₀ ∨ σ = 0 ∧ RelaxTurn d s b₀) →
    ∀ b ≤ b₀+power d (-0.1),
      h b ≤ 1/2+log (L d)/L d+1000*(log (L d)/L d)^2 := by
  filter_upwards [turn_expansion_proved,fine_log_scales] with d hturn hsc s hs σ b₀ hb₀ b hb
  let l := L d
  let ell := log l
  let u := ell/l
  obtain ⟨hl,hell,he₂,hsmall,hp⟩ := hsc
  change 1 ≤ l at hl
  change 1 ≤ ell at hell
  change ell^2 ≤ l at he₂
  change 3013*ell ≤ l at hsmall
  have hl' : 0 < l := by linarith
  have hu : 0 ≤ u := by dsimp [u]; positivity
  have hu' : 3013*u ≤ 1 := by
    dsimp [u]
    rw [← mul_div_assoc]
    exact (div_le_one hl').mpr hsmall
  have hsigma : 0 ≤ σ := by rcases hb₀ with ⟨rfl,_⟩|⟨rfl,_⟩ <;> norm_num
  have hk : 0 ≤ log 2 ∧ log 2 ≤ 1 :=
    ⟨log_nonneg (by norm_num),by linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]⟩
  have hterm : 4*ell^2+4*log 2*(ell-1)+4*(1-σ) ≤ 12*ell^2 := by
    have h₁ := mul_le_mul_of_nonneg_right hk.2 (by linarith : 0 ≤ ell-1)
    have h₂ := mul_nonneg (show 0 ≤ ell-1 by linarith) (show 0 ≤ ell by linarith)
    nlinarith only [h₁,h₂,hell,hsigma,sq_nonneg (ell-1)]
  have hturn' := (abs_le.mp (hturn s hs σ b₀ hb₀)).2
  change b₀-(4*ell/l+(4*ell^2+4*log 2*(ell-1)+4*(1-σ))/l^2) ≤ 3000*ell^3/l^3 at hturn'
  have hq : 3000*ell^3/l^3 ≤ 3000*u^2 := by
    have h := mul_le_mul_of_nonneg_left (show u ≤ 1 by linarith) (sq_nonneg u)
    rw [show 3000*ell^3/l^3 = 3000*u^2*u by dsimp [u]; ring]
    nlinarith only [h]
  have hterm' := div_le_div_of_nonneg_right hterm (sq_nonneg l)
  rw [show 12*ell^2/l^2 = 12*u^2 by dsimp [u]; ring] at hterm'
  have hp' : power d (-0.1) ≤ u^2 := by
    rw [show u^2 = ell^2/l^2 by dsimp [u]; ring]
    apply (le_div_iff₀ (sq_pos_of_pos hl')).mpr
    nlinarith only [hp,mul_nonneg (show 0 ≤ ell-1 by linarith) (show 0 ≤ ell+1 by linarith)]
  have hb' : b ≤ 4*u+3013*u^2 := by
    rw [show 4*ell/l = 4*u by dsimp [u]; ring] at hturn'
    linarith only [hb,hturn',hterm',hq,hp']
  change h b ≤ 1/2+u+1000*u^2
  by_cases hbneg : b ≤ 0
  · have he : exp b ≤ 1 := by simpa only [exp_zero] using exp_le_exp.mpr hbneg
    have hh : h b ≤ 1/2 := (div_le_iff₀ (by positivity)).mpr (by linarith)
    nlinarith only [hu,hh,sq_nonneg u]
  · have hbpos : 0 ≤ b := le_of_not_ge hbneg
    have h5 : b ≤ 5*u := by
      nlinarith only [hb',mul_le_mul_of_nonneg_left hu' hu]
    have hcube := pow_le_pow_left₀ hbpos h5 3
    have hu₃ := mul_le_mul_of_nonneg_left (show u ≤ 1 by linarith) (sq_nonneg u)
    have herr := le_trans (le_abs_self (h b-1/2-b/4)) (logistic_cubic b)
    rw [abs_of_nonneg hbpos] at herr
    nlinarith only [herr,hb',hcube,hu₃,sq_nonneg u]

theorem fine_exp_identity {d : ℕ} (hd : 0 < d) (hL : 0 < L d) :
    exp (L d/2+3*log (L d)/2) = L d / zeta d := by
  have hd' : (0:ℝ) < d := Nat.cast_pos.mpr hd
  have hz : zeta d = exp (-(L d+log (L d))/2) := by
    unfold zeta
    rw [Real.rpow_def_of_pos (mul_pos hd' hL),Real.log_mul hd'.ne' hL.ne']
    congr 1
    unfold L
    ring
  calc
    _ = exp (log (L d)- (-(L d+log (L d))/2)) := congrArg exp (by ring)
    _ = _ := by rw [Real.exp_sub,Real.exp_log hL,hz]

theorem fine_eta_sq {d : ℕ} (hd : 0 < d) (hL : 0 < L d) (B : ℝ) :
    (B*L d*zeta d)^2 = B^2*L d/d := by
  have hd' : (0:ℝ) < d := Nat.cast_pos.mpr hd
  unfold zeta
  rw [mul_pow, ← Real.rpow_mul_natCast (mul_pos hd' hL).le]
  norm_num
  rw [Real.rpow_neg_one]
  field_simp
  <;> ring

theorem fine_tail_budget {C B : ℝ} (hC : 0 ≤ C) (hB : 1024*exp C ≤ B)
    {d : ℕ} (hd : 0 < d) (hL : 0 < L d) :
    ∀ᶠ n : ℕ in atTop, ∀ k : ℝ, (n:ℝ)/2 ≤ k →
      ((n:ℝ)*d+1) *
        exp (-k*(B*L d*zeta d)^2/(2*exp (L d/2+3*log (L d)/2+C))) ≤
      exp (-(N n d*(60*B+6)*zeta d)) := by
  have hd' : (0:ℝ) < d := Nat.cast_pos.mpr hd
  have heC : 1 ≤ exp C := one_le_exp_iff.mpr hC
  have hB₀ : 1 ≤ B := by linarith
  have hz : 0 < zeta d := by unfold zeta; positivity
  let a := (60*B+6)*zeta d / (d:ℝ)
  have ha : 0 < a := div_pos (mul_pos (by linarith only [hB₀] : 0 < 60*B+6) hz) hd'
  filter_upwards [Relaxed.poly_decay d ha (show (0:ℝ) < 1 by norm_num)] with n hn k hk
  have hfac : (1:ℝ) ≤ (n:ℝ)*d+1 := by
    exact le_add_of_nonneg_left (by positivity)
  have hpol : ((n:ℝ)*d+1)*exp (-a*n) ≤ 1 := by
    refine (mul_le_mul_of_nonneg_right ?_ (exp_nonneg _)).trans hn
    simpa only [pow_one] using pow_le_pow_right₀ hfac (show 1 ≤ (4:ℕ) by decide)
  have hb : 2*(60*B+6) ≤ B^2/(4*exp C) := by
    apply (le_div_iff₀ (by positivity)).mpr
    have hx := mul_le_mul_of_nonneg_right hB (show 0 ≤ B by linarith)
    have hy := mul_le_mul_of_nonneg_right hB₀ (exp_nonneg C)
    nlinarith only [hx,hy]
  have hscale : (n:ℝ)/2*(B*L d*zeta d)^2/(2*exp (L d/2+3*log (L d)/2+C)) =
      (B^2/(4*exp C))*N n d*zeta d := by
    rw [exp_add,fine_exp_identity hd hL,fine_eta_sq hd hL,N]
    field_simp [hz.ne']
    <;> ring
  have ht : 2*a*n ≤ k*(B*L d*zeta d)^2/(2*exp (L d/2+3*log (L d)/2+C)) := by
    calc
      _ = 2*(60*B+6)*N n d*zeta d := by unfold a N; ring
      _ ≤ (B^2/(4*exp C))*N n d*zeta d :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hb (by unfold N; positivity)) hz.le
      _ ≤ _ := by rw [← hscale]; gcongr
  calc
    _ ≤ ((n:ℝ)*d+1)*exp (-a*n + -a*n) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply exp_le_exp.mpr
      convert neg_le_neg ht using 1 <;> ring
    _ ≤ _ := by
      rw [exp_add,← mul_assoc]
      have hs : -a*(n:ℝ) = -(N n d*(60*B+6)*zeta d) := by unfold a N; ring
      exact (mul_le_of_le_one_left (exp_pos _).le hpol).trans_eq (congrArg exp hs)

end
end Transition
