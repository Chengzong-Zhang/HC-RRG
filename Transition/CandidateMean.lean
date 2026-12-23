import Transition.CandidateFirst
import Transition.InsertionMoments
import Transition.PoolSize

namespace Transition
noncomputable section
open Classical Real Finset
variable {n d : ℕ}

theorem vacancy_short_lower (hd : 1000 ≤ d) {a : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 0.09) :
    exp (-a-1/(d:ℝ)) ≤ P8Hardcore.Pairing.vacancyFraction d (a/d) := by
  let x := a/(d:ℝ)
  let p := x/(1-x)
  have hd' : (1000:ℝ) ≤ d := by exact_mod_cast hd
  have hdp : (0:ℝ) < d := by linarith
  have hx : 0 ≤ x := div_nonneg ha hdp.le
  have hxd : (d:ℝ)*x = a := by dsimp [x]; field_simp
  have hxx : x ≤ 0.0001 := (div_le_iff₀ hdp).mpr (by linarith)
  have h₀ : 0 < 1-x := by linarith
  have hp : 0 ≤ p := div_nonneg hx h₀.le
  have hp₂ : p ≤ 2*x := by
    apply (div_le_iff₀ h₀).mpr
    have h := mul_le_mul_of_nonneg_right hxx hx
    nlinarith only [h,hx]
  have hp' : p ≤ 0.001 := by linarith
  have hdiff : p-x = x*p := by dsimp only [p]; field_simp; ring
  have hbound : (d:ℝ)*(x+2*x^2+(d:ℝ)*(p-x+2*p^2)) ≤ 1 := by
    have ha₂ : (d:ℝ)*p ≤ 0.18 := by
      nlinarith only [mul_le_mul_of_nonneg_left hp₂ hdp.le,hxd,ha']
    have hxSq : (d:ℝ)*x^2 ≤ 0.0001*a := by
      calc
        _ = a*x := by rw [← hxd]; ring
        _ ≤ _ := by nlinarith only [mul_le_mul_of_nonneg_left hxx ha]
    have hxp : (d:ℝ)^2*(x*p) ≤ 0.09*0.18 := by
      rw [show (d:ℝ)^2*(x*p) = ((d:ℝ)*x)*((d:ℝ)*p) by ring]
      rw [hxd]
      exact mul_le_mul ha' ha₂ (mul_nonneg hdp.le hp) (by norm_num)
    have hpSq : (d:ℝ)^2*p^2 ≤ 0.18^2 := by
      rw [← mul_pow]
      exact pow_le_pow_left₀ (mul_nonneg hdp.le hp) ha₂ 2
    rw [hdiff]
    nlinarith only [hxp,hpSq,hxSq,hxd,ha']
  have he : (1-2*x)/(1-x) = 1-p := by dsimp only [p]; field_simp; ring
  have hpp : 0 < 1-p := by linarith
  change exp (-a-1/(d:ℝ)) ≤ (1-x)*((1-2*x)/(1-x))^d
  rw [he,← Real.log_le_log_iff (exp_pos _) (mul_pos h₀ (pow_pos hpp _)),
    Real.log_exp,Real.log_mul h₀.ne' (pow_ne_zero _ hpp.ne'),
    Real.log_pow]
  have h₁ := (insertion_mean_log_bounds hx (show x ≤ 0.001 by linarith)
    (show 0 ≤ (1:ℝ) by norm_num) le_rfl).1
  have h₂ := (insertion_mean_log_bounds hp hp' (show 0 ≤ (1:ℝ) by norm_num) le_rfl).1
  simp only [one_mul] at h₁ h₂
  have hb : x+2*x^2+(d:ℝ)*(p-x+2*p^2) ≤ 1/(d:ℝ) :=
    (le_div_iff₀ hdp).mpr (by rw [mul_comm]; exact hbound)
  linarith only [hb,h₁,mul_le_mul_of_nonneg_left h₂ hdp.le,hxd]

set_option maxHeartbeats 950000 in
theorem candidate_good_bound (S B : Finset (Fin n)) (σ : Bool) (p : Pairing n d)
    (hSB : Disjoint S B) (hn : 0 < n) (hd : 1000 ≤ d) {η : ℝ}
    (hη : 0 ≤ η) (hη' : η ≤ 0.1) (hdη : 1/(d:ℝ) ≤ η/4)
    (hB : (B.card:ℝ) ≤ 0.09*N n d)
    (hS : (S.card:ℝ) ≤ (η/4)*(n*exp (-(B.card:ℝ)/N n d)))
    (hg : firstGood B σ η (observe S B σ p)) :
    (1-η)^2*(n*exp (-(if σ then (B.card:ℝ) else 0)/N n d)) ≤
      (candidateVertices S B σ p).card ∧
      (n:ℝ)/2 ≤ (candidateVertices S B σ p).card := by
  let a := (B.card:ℝ)/N n d
  let v := (n:ℝ)*exp (-a)
  have hn' : (0:ℝ) < n := Nat.cast_pos.mpr hn
  have hd' : (0:ℝ) < d := Nat.cast_pos.mpr (by omega)
  have hN : 0 < N n d := by unfold N; positivity
  have ha : 0 ≤ a := by dsimp only [a]; positivity
  have ha' : a ≤ 0.09 := (div_le_iff₀ hN).mpr hB
  have h₁ : 0 ≤ 1-η := by linarith
  have h₂ : 0 ≤ v := by dsimp only [v]; positivity
  have h₃ : (1-η)^2 ≥ 0.81 := by nlinarith only [hη',sq_nonneg (η-0.1)]
  have h₄ : 0.91 ≤ exp (-a) := by linarith only [Real.add_one_le_exp (-a),ha']
  have hle : v ≤ n := by
    exact mul_le_of_le_one_right hn'.le (exp_le_one_iff.mpr (neg_nonpos.mpr ha))
  have hSv : (S.card:ℝ) ≤ (η/4)*v := by simpa only [v,a,neg_div] using hS
  have hcard : (S.card:ℝ)+B.card ≤ n := by
    have hm := card_le_univ (S ∪ B)
    rw [card_union_of_disjoint hSB,Fintype.card_fin] at hm
    exact_mod_cast hm
  cases σ
  · have hB' : (B.card:ℝ) ≤ (η/4)*n := by
      have h := mul_le_mul_of_nonneg_right hdη hn'.le
      have h' : (B.card:ℝ) ≤ n/d := hB.trans
        (mul_le_of_le_one_left hN.le (by norm_num : (0.09:ℝ) ≤ 1))
      exact h'.trans (by convert h using 1 <;> ring)
    have hs' := hSv.trans (mul_le_mul_of_nonneg_left hle (by positivity))
    have hh : S.card+B.card ≤ n := by exact_mod_cast hcard
    rw [candidate_card_false S B p hSB,
      Nat.cast_sub (show B.card ≤ n-S.card by omega),
      Nat.cast_sub (show S.card ≤ n by omega)]
    simp only [Bool.false_eq_true,if_false,neg_zero,zero_div,exp_zero,mul_one]
    have ht : (1-η)^2 ≤ 1-η/2 := by
      have he := mul_le_mul_of_nonneg_left hη' hη
      nlinarith only [he,hη]
    exact ⟨(mul_le_mul_of_nonneg_right ht hn'.le).trans (by linarith only [hs',hB']),
      by nlinarith only [hs',hB',mul_le_mul_of_nonneg_right hη' hn'.le]⟩
  · have hax : a/(d:ℝ) = (B.card:ℝ)/n := by dsimp [a,N]; field_simp; ring
    have hv := vacancy_short_lower hd ha ha'
    rw [hax,Real.exp_sub,div_eq_mul_inv,← Real.exp_neg] at hv
    have hv' : (1-η/4)*exp (-a) ≤
        P8Hardcore.Pairing.vacancyFraction d ((B.card:ℝ)/n) := by
      rw [mul_comm]
      exact (mul_le_mul_of_nonneg_left (by linarith only [Real.add_one_le_exp (-(1/(d:ℝ))),hdη])
        (exp_pos _).le).trans hv
    have hgraph : (untouched B (observe S B true p)).card ≤
        (candidateVertices S B true p).card + (S.card:ℝ) := by
      exact_mod_cast (Nat.sub_le_iff_le_add.mp (candidate_card_ge_untouched_sub S B p))
    have hgoal : (1-η)^2*v ≤ (candidateVertices S B true p).card := by
      have hvol : ((1-η)*(1-η/4))*v ≤
          (1-η)*((n:ℝ)*P8Hardcore.Pairing.vacancyFraction d (B.card/n)) := by
        convert mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hv' hn'.le) h₁ using 1
        dsimp only [v]
        ring
      have hfin : (1-η)^2+η/4 ≤ (1-η)*(1-η/4) := by
        nlinarith only [mul_le_mul_of_nonneg_right hη' hη,hη]
      have hm := mul_le_mul_of_nonneg_right hfin h₂
      have hg' := hg rfl
      have hs' := hm.trans (hvol.trans (hg'.trans hgraph))
      rw [add_mul] at hs'
      linarith only [hs',hSv]
    refine ⟨by simpa only [if_true,neg_div,v,a] using hgoal,?_⟩
    have hs := mul_le_mul h₃ (mul_le_mul_of_nonneg_left h₄ hn'.le) (by positivity : 0 ≤ (n:ℝ)*0.91)
      (by positivity : 0 ≤ (1-η)^2)
    have hf := hs.trans hgoal
    linarith only [hf,hn']

end
end Transition
