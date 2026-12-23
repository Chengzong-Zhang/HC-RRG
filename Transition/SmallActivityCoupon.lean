import Transition.SmallActivityBridge

namespace Transition.Small
open P8Hardcore Finset
noncomputable section
open Classical
set_option maxHeartbeats 450000
attribute [local instance high] stateFintype
variable {n : ℕ}

/-- The unvisited subset starts at A. At each draw remove the sampled vertex. -/
def draw (f : Finset (Fin n) → ℝ) (A : Finset (Fin n)) :=
  (∑ i : Fin n, f (A.erase i)) / n

def count (A : Finset (Fin n)) : ℝ := A.card
def pairs (A : Finset (Fin n)) : ℝ := count A ^ 2 - count A
def survival (n : ℕ) : ℝ := 1 - 1 / n

theorem draw_count (A : Finset (Fin n)) (hn : 0 < n) :
    draw count A = survival n * count A := by
  have he (i : Fin n) : count (A.erase i) = count A - if i ∈ A then 1 else 0 := by
    by_cases hi : i ∈ A
    · have hc : 1 ≤ A.card := Finset.card_pos.mpr ⟨_, hi⟩
      simp [count,hi,Finset.card_erase_of_mem hi,Nat.cast_sub hc]
    · simp [hi, Finset.erase_eq_of_not_mem hi]
  unfold draw
  simp only [he, sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
    ← sum_filter, filter_mem_eq_inter, univ_inter, mul_one]
  unfold count survival
  field_simp
  ring

theorem draw_pairs (A : Finset (Fin n)) (hn : 0 < n) :
    draw pairs A = (1 - 2 / (n:ℝ)) * pairs A := by
  have he (i : Fin n) :
      pairs (A.erase i) = pairs A - if i ∈ A then 2 * (count A - 1) else 0 := by
    by_cases hi : i ∈ A
    · have hc : 1 ≤ A.card := Finset.card_pos.mpr ⟨_, hi⟩
      simp [pairs,count,hi,Finset.card_erase_of_mem hi,Nat.cast_sub hc]
      ring
    · simp [hi, Finset.erase_eq_of_not_mem hi]
  unfold draw
  simp only [he, sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
    ← sum_filter, filter_mem_eq_inter, univ_inter]
  unfold pairs count
  field_simp
  ring

theorem draw_eigen {f : Finset (Fin n) → ℝ} {a : ℝ}
    (h : ∀ A, draw f A = a * f A) (t : ℕ) (A : Finset (Fin n)) :
    draw^[t] f A = a ^ t * f A := by
  induction t generalizing A with
  | zero => simp
  | succ t ih =>
    rw [Function.iterate_succ_apply', draw]
    simp only [ih, ← mul_sum, mul_div_assoc]
    change a ^ t * draw f A = _
    rw [h,pow_succ,mul_assoc]

theorem missed_mean (hn : 0 < n) (t : ℕ) (A : Finset (Fin n)) :
    draw^[t] count A = survival n ^ t * count A :=
  draw_eigen (fun B => draw_count B hn) t A

theorem missed_pairs (hn : 0 < n) (t : ℕ) (A : Finset (Fin n)) :
    draw^[t] pairs A = (1 - 2 / (n:ℝ)) ^ t * pairs A :=
  draw_eigen (fun B => draw_pairs B hn) t A

theorem draw_affine (hn : 0 < n) (a b c : ℝ) (t : ℕ) (A : Finset (Fin n)) :
    draw^[t] (fun B => a * pairs B + b * count B + c) A =
      a * draw^[t] pairs A + b * draw^[t] count A + c := by
  induction t generalizing A with
  | zero => simp
  | succ t ih =>
    simp only [Function.iterate_succ_apply',draw,ih,sum_add_distrib,← mul_sum,
      sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
    field_simp
    ring

theorem missed_variance (hn : 2 ≤ n) (t : ℕ) (A : Finset (Fin n)) :
    draw^[t] (fun B => (count B - draw^[t] count A)^2) A ≤ draw^[t] count A := by
  have hn' : 0 < n := by omega
  let m := draw^[t] count A
  have hf : (fun B : Finset (Fin n) => (count B - m)^2) =
      fun B => 1 * pairs B + (1 - 2*m) * count B + m^2 := by
    funext B
    unfold pairs
    ring
  rw [hf,draw_affine hn',missed_pairs hn']
  have h0 : 0 ≤ 1 - 2 / (n:ℝ) := sub_nonneg.mpr
    ((div_le_one (by positivity)).mpr (by exact_mod_cast hn))
  have hp : (1 - 2 / (n:ℝ)) ^ t ≤ (survival n ^ t)^2 := by
    rw [← pow_mul, Nat.mul_comm, pow_mul]
    apply pow_le_pow_left₀ h0
    unfold survival
    nlinarith [sq_nonneg (1 / (n:ℝ)),show 2 / (n:ℝ) = 2 * (1/n) by ring]
  have hpair : (1 - 2 / (n:ℝ)) ^ t * pairs A ≤ m^2 := by
    unfold m
    rw [missed_mean hn',mul_pow]
    refine le_trans (mul_le_mul_of_nonneg_left ?_ (pow_nonneg h0 t))
      (mul_le_mul_of_nonneg_right hp (sq_nonneg (count A)))
    exact sub_le_self _ (Nat.cast_nonneg _)
  change 1 * _ + (1 - 2*m)*m + m^2 ≤ m
  nlinarith only [hpair]

theorem draw_minorant (hn : 0 < n) (t : ℕ) (A : Finset (Fin n)) (m : ℝ) (hm : 0 < m) :
    1 - 4 / m^2 * draw^[t] (fun B => (count B - m)^2) A ≤
      draw^[t] (fun B => if m/2 ≤ count B then 1 else 0) A := by
  induction t generalizing A with
  | zero =>
    simp only [Function.iterate_zero_apply]
    split
    · exact sub_le_self _ (by positivity)
    · next h =>
      have hh : m^2 ≤ 4*(count A - m)^2 := by
        nlinarith [mul_nonneg (show 0 ≤ m-2*count A by linarith)
          (show 0 ≤ 3*m-2*count A by linarith)]
      rw [sub_nonpos,div_mul_eq_mul_div]
      exact (le_div_iff₀ (by positivity : 0 < m^2)).mpr (by rwa [one_mul])
  | succ t ih =>
    have h := Finset.sum_le_sum (s := Finset.univ) (fun i _ => ih (A.erase i))
    simp only [sum_sub_distrib,← mul_sum,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one] at h
    simp only [Function.iterate_succ_apply',draw]
    rw [← mul_div_assoc]
    apply (le_div_iff₀ (by positivity : (0:ℝ) < n)).mpr
    rwa [sub_mul, one_mul, div_mul_cancel₀ _ (by positivity : (n:ℝ) ≠ 0)]

variable (G : Graph n) {z : ℝ}
theorem missed_dominated [Nonempty (Fin n)] (hz : 0 < z) (t : ℕ) (A : Finset (Fin n))
    (X : State G) (hA : A ⊆ X.val) (r : ℝ) :
    draw^[t] (fun B => if r ≤ count B then 1 else 0) A ≤
    (step (heatBath G z))^[t] (fun Y => if r ≤ count Y.val then 1 else 0) X := by
  induction t generalizing A X with
  | zero =>
    simp only [Function.iterate_zero_apply]
    have hh : count A ≤ count X.val := Nat.cast_le.mpr (card_le_card hA)
    split_ifs <;> linarith
  | succ t ih =>
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply',draw,heatBath_step_eq G z hz,
      Fintype.card_fin]
    apply div_le_div_of_nonneg_right _ (by positivity)
    apply Finset.sum_le_sum
    intro i _
    rw [site_step_eq_common_coin G z hz]
    have he := ih (A.erase i) (eraseState G X i) (fun j hj =>
      (eraseState_mem_of_ne G X (ne_of_mem_erase hj)).mpr (hA (mem_of_mem_erase hj)))
    have ho := ih (A.erase i) (occupyIfAvailable G X i) (fun j hj =>
      (occupyIfAvailable_mem_of_ne G X (ne_of_mem_erase hj)).mpr (hA (mem_of_mem_erase hj)))
    have h0 : 0 ≤ z / (1+z) := by positivity
    have h1 : 0 ≤ 1 - z / (1+z) :=
      sub_nonneg.mpr ((div_le_one (by positivity)).mpr (by linarith))
    linarith only [mul_le_mul_of_nonneg_left he h1,mul_le_mul_of_nonneg_left ho h0]

end
end Transition.Small
