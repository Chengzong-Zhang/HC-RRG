import Transition.GeometrySupportCount

namespace Transition
noncomputable section
open P8Hardcore Finset Real Classical

def jointSmall (C : ℝ) := 0.000001/(C+1)
def jointDegree (C : ℝ) :=
  ⌈Real.log (1.05/jointSmall C)/jointSmall C⌉₊

theorem joint_degree_budget {C : ℝ} (hC : 1 ≤ C) :
    jointKappa C*jointDegree C ≤ 0.001 := by
  let a := jointSmall C
  have hC' : 0 < C+1 := by linarith
  have ha : 0 < a := by unfold a jointSmall; positivity
  have ha' : a ≤ 0.000001 := (div_le_iff₀ hC').mpr (by linarith)
  have hl : 0 ≤ Real.log (1.05/a) := Real.log_nonneg ((le_div_iff₀ ha).mpr (by linarith))
  have h₁ : (jointDegree C:ℝ) ≤ Real.log (1.05/a)/a+1 :=
    (Nat.ceil_lt_add_one (div_nonneg hl ha.le)).le
  have h₂ : Real.log (1.05/a) ≤ 1.05/a-1 := Real.log_le_sub_one_of_pos (by positivity)
  have h₃ := mul_le_mul_of_nonneg_right h₂ ha.le
  rw [sub_mul,div_mul_cancel₀ _ ha.ne'] at h₃
  have h₄ := mul_le_mul_of_nonneg_right h₁ (sq_nonneg a)
  rw [add_mul,sq,← mul_assoc (Real.log (1.05/a)/a),div_mul_cancel₀ _ ha.ne'] at h₄
  change a^2/10000*(jointDegree C:ℝ) ≤ 0.001
  nlinarith only [ha,ha',h₃,h₄,mul_le_mul_of_nonneg_right ha' ha.le]

theorem joint_profile_upper {d : ℕ} {C r u s t B θ : ℝ}
    (hC : 1 ≤ C) (hd : 0 < d) (hl : 100000000 ≤ L d)
    (hs : Scale d s) (hr : 1.9*L d ≤ r) (ht : 0 ≤ t) (hu : 0 ≤ u)
    (ht' : t ≤ (jointDegree C:ℝ)*r/2)
    (hprop : r+u/2 ≤ s+2*jointKappa C*t+power d (-jointKappa C/3))
    (hθ : 0.48 ≤ θ) (hθ' : θ ≤ 1)
    (hb : B ≤ θ*r - (2/3)*(jointSmall C)^2*t + 2*jointSmall C*u) :
    r+u < 10*L d ∧ B ≤ θ*s+power d (-jointKappa C/3) := by
  let κ := jointKappa C
  have hk : 0 < κ := (jointKappa_range hC).1
  have hp : 0 ≤ power d (-κ/3) := by unfold power; positivity
  have hp' : power d (-κ/3) ≤ 1 :=
    rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast hd : (1:ℝ) ≤ d) (by linarith)
  have h₀ : 0 < r := by linarith
  obtain ⟨_,hs',_⟩ := scale_sandwich hd hl hs
  have ha : jointSmall C ≤ 0.000001 :=
    (div_le_iff₀ (by linarith : 0 < C+1)).mpr (by linarith)
  change r+u/2 ≤ s+2*κ*t+power d (-κ/3) at hprop
  have hkt : κ*t ≤ 0.001*r/2 := by
    have h₁ : κ*jointDegree C ≤ 0.001 := joint_degree_budget hC
    linarith only [mul_le_mul_of_nonneg_left ht' hk.le,
      mul_le_mul_of_nonneg_right h₁ h₀.le]
  have he : (jointSmall C)^2 = 10000*κ := by unfold κ jointKappa jointSmall; ring
  rw [he] at hb
  constructor
  · linarith only [hprop,hkt,hp',hs',hl,h₀]
  · linarith only [hb,mul_le_mul_of_nonneg_left hprop (by linarith : 0 ≤ θ),
      mul_le_mul_of_nonneg_right hθ' hp,mul_le_mul_of_nonneg_right hθ' (mul_nonneg hk.le ht),
      mul_le_mul_of_nonneg_right hθ hu,mul_le_mul_of_nonneg_right ha hu,
      mul_nonneg hk.le ht,hu]

end
end Transition
#print axioms Transition.joint_profile_upper

