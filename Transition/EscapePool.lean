import Transition.EscapeColors
import Transition.ExposureScale

namespace Transition.EscapeMarks
noncomputable section
open Real Finset Classical Vacancy
variable {n d : ℕ} (S B : Finset (Fin n)) (p : Pairing n d)

structure PoolControl (d : ℕ) (M n : ℝ) : Prop where
  lo : (1-3*L d/d)*n*d ≤ M
  hi : M ≤ n*d

theorem control (hd : 0 < d) (hn : 0 < n) (hL : 1 ≤ L d)
    (hSB : Disjoint S B)
    (hS : (S.card:ℝ) ≤ 2*L d*N n d) (hB : (B.card:ℝ) ≤ 0.02*L d*N n d) :
    PoolControl d (Fintype.card (remainingPool S B true p)) n := by
  obtain ⟨hl,hu⟩ := remainingPool_card_bounds S B true p hSB
  refine ⟨?_,by exact_mod_cast hu⟩
  have h : (n:ℝ) ≤ ((n-S.card-2*B.card:ℕ):ℝ)+S.card+2*B.card := by
    exact_mod_cast (by omega : n ≤ n-S.card-2*B.card+S.card+2*B.card)
  refine le_trans ?_ (Nat.cast_le.mpr hl)
  rw [Nat.cast_mul]
  apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
  have hLN : 0 ≤ L d*N n d := mul_nonneg (by linarith) (by unfold N; positivity)
  rw [show (1-3*L d/d)*(n:ℝ) = n - 3*L d*N n d by unfold N; ring]
  linarith only [h,hS,hB,hLN]

theorem PoolControl.bound {M x z : ℝ} (hn : 0 < n) (hd : 0 < d) (hL : 1 ≤ L d)
    (hdL : 3*L d/d ≤ 0.0007) (hc : PoolControl d M n)
    (hx : x ≤ 2*L d) (hz : 0 ≤ z) (he : M*z ≤ (n:ℝ)*x) :
    z ≤ 0.001 ∧ (d:ℝ)*z ≤ 2.01*L d ∧
    (d:ℝ)*z - x + 2*d*z^2 ≤ 44*(L d)^2/d := by
  have hn' : (0:ℝ)<n := by positivity
  have hd' : (0:ℝ)<d := by positivity
  have h₁ : (1-3*L d/d)*((d:ℝ)*z) ≤ x := by
    apply le_of_mul_le_mul_left _ hn'
    linarith only [(mul_le_mul_of_nonneg_right hc.lo hz).trans he]
  have hd₀ := mul_nonneg hd'.le hz
  have h₂ := mul_le_mul_of_nonneg_right hdL hd₀
  have hdz : (d:ℝ)*z ≤ 2.01*L d := by linarith only [hx,h₁,h₂,hL]
  have hs : z ≤ 0.001 := by
    apply le_of_mul_le_mul_left _ hd'
    linarith only [(div_le_iff₀ hd').mp hdL,hdz]
  refine ⟨hs,hdz,?_⟩
  apply (le_div_iff₀ hd').mpr
  have hm := mul_le_mul_of_nonneg_right h₁ hd'.le
  rw [show (1-3*L d/d)*(d*z)*d = (d:ℝ)*z*d-3*L d*(d*z) by field_simp; ring] at hm
  linarith only [hm,mul_le_mul_of_nonneg_left hdz (by linarith : 0 ≤ L d),
    pow_le_pow_left₀ hd₀ hdz 2,sq_nonneg (L d)]

theorem pigment_zero (u : Fin n) : pigment B p u = some 0 ↔ ∀ j, (p.val (u,j)).1 ∉ B := by
  simp [pigment,Fin.ext_iff,hitsB,filter_eq_empty_iff]

theorem rate_zero [Nonempty (remainingPool S B true p)] (hSB : Disjoint S B)
    (e : remainingSource S B true p ↪ remainingPool S B true p) :
    exposedLaw S B p (pigment B p) none e (some 0) = poolMarkRate S B true p := by
  let w := exposedLaw S B p (pigment B p) none e
  have h := exposedLaw_sum S B p hSB (pigment B p) none
    (fun c => if c = some 0 then (1:ℝ) else 0) (by simp) e
  simp only [expectation,mul_ite,mul_one,mul_zero,sum_ite_eq',mem_univ,if_true] at h
  unfold poolMarkRate
  apply (eq_div_iff (Nat.cast_ne_zero.mpr Fintype.card_pos.ne')).mpr
  rw [mul_comm,h,remaining,← sum_boole,mul_sum]
  apply sum_congr rfl
  intro u _
  simp only [pigment_zero]
  split_ifs with hh
  · simp [hitsB,filter_eq_empty_iff.mpr (fun j _ => hh j)]
  · simp

theorem rate_control [Nonempty (remainingPool S B true p)]
    (hSB : Disjoint S B) (hn : 0 < n) (hd : 0 < d)
    (hL : 1 ≤ L d) (hdL : 3*L d/d ≤ 0.0007)
    (hS : (S.card:ℝ) ≤ 2*L d*N n d) (hB : (B.card:ℝ) ≤ 0.02*L d*N n d)
    (e : remainingSource S B true p ↪ remainingPool S B true p) :
    let w := exposedLaw S B p (pigment B p) none e
    let z := poolMarkRate S B true p
    let x := (remaining S B p).card/N n d
    z ≤ 0.001 ∧ (d:ℝ)*z ≤ 2.01*L d ∧
    (d:ℝ)*z - x + 2*d*z^2 ≤ 44*(L d)^2/d ∧
    (d:ℝ)*expectation w (markFlag (· ≠ none)) ≤ 4*L d := by
  let M : ℝ := Fintype.card (remainingPool S B true p)
  have hM : 0 < M := Nat.cast_pos.mpr Fintype.card_pos
  have hN : 0 < N n d := by unfold N; positivity
  have hc := control S B p hd hn hL hSB hS hB
  have hx : (remaining S B p).card/N n d ≤ 2*L d := (div_le_iff₀ hN).mpr
    ((Nat.cast_le.mpr (card_filter_le _ _)).trans hS)
  have he : M * poolMarkRate S B true p ≤ (n:ℝ)*((remaining S B p).card/N n d) := by
    unfold poolMarkRate
    rw [mul_div_cancel₀ _ hM.ne',N]
    exact le_of_eq (by field_simp; ring)
  obtain ⟨h₁,h₂,h₃⟩ := hc.bound hn hd hL hdL hx
    (by unfold poolMarkRate; positivity) he
  refine ⟨h₁,h₂,h₃,?_⟩
  let w := exposedLaw S B p (pigment B p) none e
  have ht : M * expectation w (markFlag (· ≠ none)) ≤ (n:ℝ)*(2*L d) := by
    unfold w
    rw [exposedLaw_sum S B p hSB _ _ _ (by simp [markFlag])]
    calc
      _ ≤ ∑ _ ∈ S, (d:ℝ) := sum_le_sum fun u _ => by simp [markFlag,pigment]
      _ ≤ _ := by
        rw [sum_const,nsmul_eq_mul]
        exact (mul_le_mul_of_nonneg_right hS (Nat.cast_nonneg _)).trans_eq
          (by unfold N; field_simp; ring)
  have ht₀ : 0 ≤ expectation w (markFlag (· ≠ none)) :=
    sum_nonneg fun i _ => mul_nonneg ((exposedLaw_prob S B p (pigment B p) none e).1 i)
      (by unfold markFlag; split <;> norm_num)
  exact (hc.bound hn hd hL hdL le_rfl ht₀ ht).2.1.trans (by linarith)

end
end Transition.EscapeMarks
#print axioms Transition.EscapeMarks.rate_control
#print axioms Transition.EscapeMarks.rate_zero
