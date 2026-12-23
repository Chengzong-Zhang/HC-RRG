import P8Hardcore.BinomialMode
import P8Hardcore.PairingChernoff

namespace P8Hardcore

noncomputable section
open Classical

variable {A B : Type*} [Fintype A] [Fintype B]

private def markSlices : Finset (A × B) ≃ (A → Finset B) where
  toFun Z a := Finset.univ.filter fun b => (a, b) ∈ Z
  invFun Y := Finset.univ.filter fun z => z.2 ∈ Y z.1
  left_inv Z := by ext x; rcases x with ⟨a, b⟩; simp
  right_inv Y := by funext a; ext b; simp

private theorem mem_markSlices (Z : Finset (A × B)) (a : A) (b : B) :
    b ∈ markSlices Z a ↔ (a, b) ∈ Z := by simp [markSlices]

private theorem bernoulliWeight_univ_eq_prod {I : Type*} [Fintype I] (q : ℝ) (Z : Finset I) :
    bernoulliWeight Finset.univ (fun _ => q) Z =
      ∏ i, if i ∈ Z then q else 1 - q := by
  rw [bernoulliWeight, Finset.prod_ite]
  have h : (Finset.univ.filter (· ∉ Z)) = Finset.univ \ Z := by
    ext i
    simp
  rw [Finset.filter_univ_mem, h]

private theorem bernoulliWeight_markSlices (q : ℝ) (Z : Finset (A × B)) :
    bernoulliWeight Finset.univ (fun _ => q) Z =
      ∏ a : A, bernoulliWeight Finset.univ (fun _ => q) (markSlices Z a) := by
  simp only [bernoulliWeight_univ_eq_prod, Fintype.prod_prod_type, mem_markSlices]
  apply Finset.prod_congr rfl
  intro a _
  apply Finset.prod_congr rfl
  intro b _
  by_cases h : (a, b) ∈ Z <;> simp only [h, if_true, if_false]

def untouchedGroups (Z : Finset (A × B)) : ℝ :=
  ∑ a : A, if markSlices Z a = ∅ then 1 else 0

theorem untouchedGroups_eq_sum (Z : Finset (A × B)) :
    untouchedGroups Z = ∑ a : A, if ∀ b : B, (a, b) ∉ Z then 1 else 0 := by
  unfold untouchedGroups
  apply Finset.sum_congr rfl
  intro a _
  have h : markSlices Z a = ∅ ↔ ∀ b : B, (a, b) ∉ Z := by
    constructor
    · intro he b hb
      have hb' := (mem_markSlices Z a b).mpr hb
      simpa [he] using hb'
    · intro he
      ext b
      simp [mem_markSlices, he b]
  exact if_congr h rfl rfl

private theorem bernoulliWeight_sum_univ {I : Type*} [Fintype I] (q : ℝ) :
    (∑ Z : Finset I, bernoulliWeight Finset.univ (fun _ => q) Z) = 1 := by
  have h : (Finset.univ : Finset I).powerset = (Finset.univ : Finset (Finset I)) := by
    ext Z
    simp
  rw [← h]
  exact bernoulliWeight_sum _ _

private theorem single_group_exp (q t : ℝ) :
    (∑ Z : Finset B, bernoulliWeight Finset.univ (fun _ => q) Z * (if Z = ∅ then Real.exp t else 1)) =
      1 + (1 - q)^(Fintype.card B) * (Real.exp t - 1) := by
  have he (Z : Finset B) : bernoulliWeight Finset.univ (fun _ => q) Z *
      (if Z = ∅ then Real.exp t else 1) =
      bernoulliWeight Finset.univ (fun _ => q) Z +
      (if Z = ∅ then bernoulliWeight Finset.univ (fun _ => q) Z * (Real.exp t - 1) else 0) := by
    split_ifs <;> ring
  simp only [he, Finset.sum_add_distrib, bernoulliWeight_sum_univ]
  rw [Finset.sum_eq_single (∅ : Finset B)]
  · simp [bernoulliWeight]
  · intro _ _ h
    exact if_neg h
  · simp

/-- For independent half-edge marks, untouched groups have a binomial
moment generating function without a finite-population mean correction. -/
theorem untouchedGroups_mgf (q t : ℝ) :
    finiteMGF (fun Z : Finset (A × B) => bernoulliWeight Finset.univ (fun _ => q) Z)
      untouchedGroups t =
      (1 + (1 - q)^(Fintype.card B) * (Real.exp t - 1))^(Fintype.card A) := by
  unfold finiteMGF
  let f (Z : Finset B) := bernoulliWeight Finset.univ (fun _ => q) Z * (if Z = ∅ then Real.exp t else 1)
  calc
    _ = ∑ Z : Finset (A × B), ∏ a : A, f (markSlices Z a) := by
      apply Finset.sum_congr rfl
      intro Z _
      change bernoulliWeight Finset.univ (fun _ => q) Z * Real.exp (t * untouchedGroups Z) = _
      rw [bernoulliWeight_markSlices, untouchedGroups, Finset.mul_sum, Real.exp_sum, ← Finset.prod_mul_distrib]
      apply Finset.prod_congr rfl
      intro a _
      congr 1
      by_cases h : markSlices Z a = ∅ <;> simp [f, h]
    _ = ∑ Y : (A → Finset B), ∏ a : A, f (Y a) := Fintype.sum_equiv markSlices _ _ (fun _ => rfl)
    _ = ∏ _ : A, ∑ Z : Finset B, f Z := (Fintype.prod_sum _).symm
    _ = _ := by simp only [f, single_group_exp, Finset.prod_const, Finset.card_univ]

private theorem untouchedGroups_centered_mgf (q : ℝ) (hq : 0 ≤ q) (hq₁ : q ≤ 1)
    (t : ℝ) (ht : |t| ≤ 1) :
    let v := (Fintype.card A : ℝ) * (1 - q)^(Fintype.card B)
    finiteMGF (fun Z : Finset (A × B) => bernoulliWeight Finset.univ (fun _ => q) Z)
      (fun Z => untouchedGroups Z - v) t ≤ Real.exp (v * t^2) := by
  let r := (1 - q)^(Fintype.card B)
  let v := (Fintype.card A : ℝ) * r
  have hr : 0 ≤ r := pow_nonneg (sub_nonneg.mpr hq₁) _
  have hr₁ : r ≤ 1 := by
    simpa only [one_pow] using pow_le_pow_left₀ (sub_nonneg.mpr hq₁) (sub_le_self 1 hq) (Fintype.card B)
  have hbase : 0 ≤ 1 + r * (Real.exp t - 1) := by
    rw [show 1 + r * (Real.exp t - 1) = (1 - r) + r * Real.exp t by ring]
    exact add_nonneg (sub_nonneg.mpr hr₁) (mul_nonneg hr (Real.exp_nonneg _))
  have heq : finiteMGF (fun Z : Finset (A × B) => bernoulliWeight Finset.univ (fun _ => q) Z)
      (fun Z => untouchedGroups Z - v) t =
      Real.exp (-(t * v)) * (1 + r * (Real.exp t - 1))^(Fintype.card A) := by
    rw [← untouchedGroups_mgf (A := A) (B := B) q t, finiteMGF, finiteMGF, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro Z _
    rw [mul_sub, Real.exp_sub, Real.exp_neg, div_eq_mul_inv]
    ring
  change finiteMGF (fun Z : Finset (A × B) => bernoulliWeight Finset.univ (fun _ => q) Z)
    (fun Z => untouchedGroups Z - v) t ≤ Real.exp (v * t^2)
  rw [heq]
  have h₁ : 1 + r * (Real.exp t - 1) ≤ Real.exp (r * (Real.exp t - 1)) := by
    simpa only [add_comm] using Real.add_one_le_exp (r * (Real.exp t - 1))
  have h₂ := pow_le_pow_left₀ hbase h₁ (Fintype.card A)
  rw [← Real.exp_nat_mul] at h₂
  refine (mul_le_mul_of_nonneg_left h₂ (Real.exp_nonneg _)).trans ?_
  rw [← Real.exp_add]
  apply Real.exp_le_exp.mpr
  have h := (le_abs_self (Real.exp t - 1 - t)).trans (Real.abs_exp_sub_one_sub_id_le ht)
  have hv : 0 ≤ v := mul_nonneg (Nat.cast_nonneg _) hr
  have hh := mul_le_mul_of_nonneg_left h hv
  dsimp only [v] at hh ⊢
  linarith only [hh]

/-- A two-sided tail for the number of untouched groups under independent
marks. The variance budget is the expected number of untouched groups. -/
theorem untouchedGroups_tail (q : ℝ) (hq : 0 ≤ q) (hq₁ : q ≤ 1) (z : ℝ) (hz : 0 < z) :
    let v := (Fintype.card A : ℝ) * (1 - q)^(Fintype.card B)
    (∑ Z : Finset (A × B), if z < |untouchedGroups Z - v| then
      bernoulliWeight Finset.univ (fun _ => q) Z else 0) ≤
      2 * Real.exp (-(z^2 / (4 * (v + z)))) := by
  let v := (Fintype.card A : ℝ) * (1 - q)^(Fintype.card B)
  let μ (Z : Finset (A × B)) := bernoulliWeight Finset.univ (fun _ => q) Z
  let Y (Z : Finset (A × B)) := untouchedGroups Z - v
  have hμ (Z : Finset (A × B)) : 0 ≤ μ Z := bernoulliWeight_nonneg _ _ (fun _ => ⟨hq, hq₁⟩) _
  have hv : 0 ≤ v := mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (sub_nonneg.mpr hq₁) _)
  have hp := finite_bernstein_from_mgf μ Y hμ 1 v z zero_lt_one hv hz fun a ha =>
    untouchedGroups_centered_mgf q hq hq₁ a (by simpa only [abs_of_nonneg ha.1, div_one] using ha.2)
  have hn := finite_bernstein_from_mgf μ (fun Z => -Y Z) hμ 1 v z zero_lt_one hv hz (fun a ha => by
    have he : finiteMGF μ (fun Z => -Y Z) a = finiteMGF μ Y (-a) := by
      unfold finiteMGF
      exact Finset.sum_congr rfl fun Z _ => by rw [mul_neg, neg_mul]
    rw [he]
    simpa only [neg_sq] using untouchedGroups_centered_mgf q hq hq₁ (-a)
      (by simpa only [abs_neg, abs_of_nonneg ha.1, div_one] using ha.2))
  change (∑ Z, if z < |Y Z| then μ Z else 0) ≤ _
  calc
    _ ≤ (∑ Z, if z < Y Z then μ Z else 0) + ∑ Z, if z < -Y Z then μ Z else 0 := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_le_sum
      intro Z _
      rcases le_total 0 (Y Z) with h | h
      · rw [abs_of_nonneg h, if_neg (show ¬z < -Y Z by linarith only [h, hz]), add_zero]
      · rw [abs_of_nonpos h, if_neg (show ¬z < Y Z by linarith only [h, hz]), zero_add]
    _ ≤ _ := by simpa only [one_mul, ← two_mul] using add_le_add hp hn

end
end P8Hardcore
