import Transition.EscapeMarkSecond
import Transition.EscapeBlock

namespace Transition.EscapeMarks
noncomputable section
open Real Finset Classical Vacancy
variable {C : Type} [Fintype C] {d : ℕ}

def score (a f : C → ℝ) (t : ℝ) (g : Fin d → C) :=
  vacancy a g * max (markSum f g - t) 0

def scoreVar (L : ℝ) := 2*(4*L^2*exp (exp 1*8))+2

theorem score_nonneg (a f : C → ℝ) (t : ℝ) (ha : ∀ c, 0 ≤ a c) (g : Fin d → C) :
    0 ≤ score a f t g :=
  mul_nonneg (prod_nonneg fun _ _ => ha _) (le_max_right _ _)

theorem score_lower (p a f : C → ℝ) (t : ℝ)
    (hp : P8Hardcore.IsProbability p) (ha : ∀ c, 0 ≤ a c) (ha' : ∀ c, a c ≤ 1)
    (hf : ∀ c, 0 ≤ f c) :
    (expectation p a)^d * ((d:ℝ)*expectation p (fun c => a c*f c) - t) ≤
      expectation (C:=Fin d → C) (colorWeight p) (score a f t) := by
  have h₀ : 0 ≤ expectation p a := sum_nonneg fun i _ => mul_nonneg (hp.1 i) (ha i)
  have h₁ : expectation p a ≤ 1 := le_trans
    (sum_le_sum fun i _ => mul_le_of_le_one_right (hp.1 i) (ha' i)) hp.2.le
  have h₂ : 0 ≤ expectation p (fun c => a c*f c) :=
    sum_nonneg fun i _ => mul_nonneg (hp.1 i) (mul_nonneg (ha i) (hf i))
  refine le_trans ?_ (positive_mark_sum_lower p a f hp.1 ha t)
  have hh := mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one h₀ h₁ (Nat.sub_le d 1))
    (mul_nonneg (Nat.cast_nonneg (α:=ℝ) d) h₂)
  linarith only [hh]

theorem score_upper (p a f : C → ℝ) (t : ℝ) (P : C → Prop) {L : ℝ}
    (hp : P8Hardcore.IsProbability p) (ha : ∀ c, 0 ≤ a c) (ha' : ∀ c, a c ≤ 1)
    (hf : ∀ c, f c ≤ markFlag P c) (ht : -1 ≤ t)
    (hL : 1 ≤ L) (hmark : (d:ℝ)*expectation p (markFlag P) ≤ 4*L)
    (ha₂ : 0.5 ≤ expectation p (fun c => a c^2)) :
    expectation (C:=Fin d → C) (colorWeight p) (fun x => score a f t x^2) ≤
      (expectation p (fun c => a c^2))^d * scoreVar L := by
  let b := fun c => a c^2
  let q := markTilt p b
  have hb : 0 < expectation p b := lt_of_lt_of_le (by norm_num) ha₂
  have hq : P8Hardcore.IsProbability q := markTilt_probability p b hp.1
    (fun _ => sq_nonneg _) hb
  have hmark' : (d:ℝ)*expectation q (markFlag P) ≤ 8*L := by
    have he : expectation q (markFlag P) ≤ 2*expectation p (markFlag P) := by
      unfold expectation
      rw [mul_sum]
      apply sum_le_sum
      intro c _
      have hflag : 0 ≤ markFlag P c := by unfold markFlag; split <;> norm_num
      rw [← mul_assoc]
      apply mul_le_mul_of_nonneg_right _ hflag
      apply (div_le_iff₀ hb).mpr
      have hb' : b c ≤ 1 := by simpa [b] using pow_le_pow_left₀ (ha c) (ha' c) 2
      exact (mul_le_of_le_one_right (hp.1 c) hb').trans
        (by linarith only [mul_le_mul_of_nonneg_left ha₂ (hp.1 c)])
    linarith only [mul_le_mul_of_nonneg_left he (Nat.cast_nonneg (α:=ℝ) d),hmark]
  let T := fun g : Fin d → C => max (markSum f g-t) 0 ^ 2
  have hs (g : Fin d → C) : score a f t g ^ 2 = vacancy b g * T g := by
    unfold score vacancy b T
    rw [mul_pow,prod_pow]
  simp_rw [hs]
  rw [markTilt_expectation p b hb.ne' T]
  apply mul_le_mul_of_nonneg_left _ (pow_nonneg hb.le _)
  have hT (g : Fin d → C) : T g ≤ 2*(markSum (markFlag P) g)^2 + 2 := by
    have h₁ : markSum f g ≤ markSum (markFlag P) g := sum_le_sum fun i _ => hf _
    have h₂ : 0 ≤ markSum (markFlag P) g := sum_nonneg fun i _ => by
      unfold markFlag; split <;> norm_num
    have h₃ : max (markSum f g-t) 0 ≤ markSum (markFlag P) g + 1 :=
      max_le (by linarith) (by linarith)
    exact (pow_le_pow_left₀ (le_max_right _ _) h₃ 2).trans
      (by nlinarith only [sq_nonneg (markSum (markFlag P) g - 1)])
  refine le_trans (sum_le_sum (s:=univ) fun g _ => mul_le_mul_of_nonneg_left (hT g)
    (show 0 ≤ colorWeight q g from prod_nonneg fun _ _ => hq.1 _)) ?_
  have h₂ := markCount_second q hq P hL (by norm_num) hmark'
  unfold expectation at h₂
  unfold scoreVar
  calc
    _ = 2*(∑ g : Fin d → C, colorWeight q g * (markSum (markFlag P) g)^2) +
        2*(∑ g : Fin d → C, colorWeight q g) := by
      rw [mul_sum,mul_sum,← sum_add_distrib]
      exact sum_congr rfl fun g _ => by ring
    _ ≤ _ := by rw [block_mass q hq.2]; linarith only [h₂]

end
end Transition.EscapeMarks
#print axioms Transition.EscapeMarks.score_lower
#print axioms Transition.EscapeMarks.score_upper
