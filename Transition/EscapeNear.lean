import Transition.EscapeMarksRoot
import Transition.EscapeSlope

namespace Transition.EscapeMarks
noncomputable section
open Real Finset Classical
variable {d : ℕ} {s β b F a R q : ℝ}

structure Near (d : ℕ) (s β b a R q F : ℝ) (x : ℕ → ℝ) : Prop where
  scale : Scale d s
  turn : Turn d s β
  lower : -0.01*L d ≤ b
  upper : b ≤ β-power d (-0.2)
  nonneg : 0 ≤ R
  cap : R ≤ q
  size : q ≤ 2*L d
  sharp : q ≤ s+eps d
  xone : x 1 ≤ q-R
  xzero : x 0 = (1-Transition.h b)*R
  region : a ≤ 0.02*L d
  pos : 0 < F
  identity : log F = L d+b-a-Transition.h b*R
  mass : F*(1-eps d) ≤ a+eps d
  step : ∀ i < K d, F*(x i-eps d) ≤ ((i:ℝ)+1)*x (i+1)+eps d
  last : q-R ≤ 0.05*L d → F*(weightedExcess d x-eps d) ≤ q-R-3*a+4*eps d

variable {x : ℕ → ℝ}

theorem Near.coarse (z : Near d s β b a R q F x) (r : SharpDegree d) :
    F ≤ 0.021*L d ∧ 0.96*L d ≤ Transition.h b*R ∧ -0.1 ≤ b := by
  have hl := r.hL
  have he := r.eps_small
  have hf : F ≤ 0.021*L d := by
    linarith only [mul_le_mul_of_nonneg_left he z.pos.le,z.mass,z.region,he,hl]
  have hlog : log F ≤ 0.001*L d := (Real.log_le_log z.pos (hf.trans
    (by linarith : 0.021*L d ≤ L d))).trans (log_large hl)
  have ht : 0.96*L d ≤ Transition.h b*R := by
    linarith only [z.lower,z.region,z.identity,hlog,hl]
  have hb : 0.48 ≤ Transition.h b := by
    have hp : 0 ≤ Transition.h b := by unfold Transition.h; positivity
    apply le_of_mul_le_mul_right _ (by linarith : 0 < 2*L d)
    linarith only [ht,mul_le_mul_of_nonneg_left (z.cap.trans z.size) hp]
  unfold Transition.h at hb
  rw [le_div_iff₀ (by positivity)] at hb
  have h : exp (-b) ≤ 1.09 := by
    rw [exp_neg,inv_eq_one_div,div_le_iff₀ (exp_pos _)]
    linarith only [hb]
  exact ⟨hf,ht,by linarith only [h,add_one_le_exp (-b)]⟩

theorem Near.coarse_sharp (z : Near d s β b a R q F x) (r : SharpDegree d) :
    1.95*L d ≤ R ∧ q-R ≤ 0.05*L d ∧ F ≤ 0.06 := by
  obtain ⟨hf,_,hb⟩ := z.coarse r
  have hl := r.hL
  have he := r.eps_small
  have hp := r.hd
  have hpow : 0 ≤ power d (-0.2) := by unfold power; positivity
  have ht := r.tH z.scale z.turn (by linarith [z.upper] : b ≤ β)
  have hlog : log F ≤ 0.001*L d := (Real.log_le_log z.pos (hf.trans
    (by linarith : 0.021*L d ≤ L d))).trans (log_large hl)
  have hr : 1.95*L d ≤ R := by
    linarith only [mul_le_mul_of_nonneg_right ht z.nonneg,z.identity,z.region,hlog,hb,hl]
  have hc : q-R ≤ 0.05*L d := by linarith only [hr,z.size]
  have h₀ : 0.96*L d ≤ x 0-eps d := by
    linarith only [mul_le_mul_of_nonneg_right ht z.nonneg,z.xzero,hr,he,hl]
  have h₁ := z.step 0 r.ks.1
  norm_num at h₁
  refine ⟨hr,hc,?_⟩
  apply le_of_mul_le_mul_right _ (by linarith : 0 < 0.96*L d)
  linarith only [h₁,hc,z.xone,mul_le_mul_of_nonneg_left h₀ z.pos.le,he,hl]

theorem Near.star_coeff (z : Near d s β b a R q F x) (r : SharpDegree d) :
    1/3 ≤ Transition.h (b-F) ∧ Transition.h (b-F) ≤ 1 ∧
    Transition.h (b-F)*(R+(1-Transition.h b)*R*(exp F-1)) = Transition.h b*R := by
  have h := (z.coarse r).2.2
  have hf := (z.coarse_sharp r).2.2
  unfold Transition.h
  refine ⟨(le_div_iff₀ (by positivity)).mpr (by linarith [add_one_le_exp (b-F)]),
    (div_le_one (by positivity)).mpr (by linarith),?_⟩
  rw [exp_sub]
  field_simp
  ring

end
end Transition.EscapeMarks
#print axioms Transition.EscapeMarks.Near.coarse_sharp
#print axioms Transition.EscapeMarks.Near.star_coeff
