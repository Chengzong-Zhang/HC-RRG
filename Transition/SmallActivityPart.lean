import Transition.SmallActivityRadius
import Transition.SmallActivityCore
namespace Transition.Part
open P8Hardcore Finset
noncomputable section
open Classical
set_option maxHeartbeats 800000
variable {n : ℕ}
variable (G : Graph n) (W : Finset (Fin n))

abbrev Seed (k n : ℕ) := Fin k × Rank n
abbrev Oracle (k n : ℕ) := Seed k n → Finset (Fin n) → Fin n → Fin n

def Valid {k : ℕ} (L : Oracle k n) (r : ℕ) (η ζ : ℝ) : Prop :=
  (∀ s A i j, i ∈ A → j ∈ A → L s A i = L s A j → Close G r i j) ∧
  (∀ s A Z i, Agree G A Z r i → (i ∈ A ↔ i ∈ Z) ∧ block A (L s A) i = block Z (L s Z) i) ∧
  ∀ A, sparse G A η → (∑ s : Seed k n, cut G A (L s A)) ≤
    2 * ζ * A.card * Fintype.card (Seed k n)

def oracle (k : ℕ) : Oracle k n := fun s A => labels G k s.2 s.1.val A

theorem large_rounds {ζ : ℝ} (hz : 0 < ζ) {d : ℕ} (hd : 3 ≤ d) :
    ∃ (η : ℝ) (k : ℕ), 0 < η ∧ 0 < k ∧
      4 * (d:ℝ) + k * (4*d*η + 4 / ((k:ℝ)+1)) ≤ 2 * ζ * k := by
  have hd' : (0:ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  obtain ⟨k,hk⟩ := exists_nat_gt ((4*(d:ℝ)+4)/ζ)
  have hk' : (0:ℝ) < k := lt_trans (by positivity) hk
  refine ⟨ζ/(4*d),k,by positivity,by exact_mod_cast hk',?_⟩
  rw [mul_div_cancel₀ ζ (by positivity : 4*(d:ℝ) ≠ 0),mul_add,
    ← mul_div_assoc]
  have hle : (k:ℝ)*4 / ((k:ℝ)+1) ≤ 4 := by
    rw [div_le_iff₀ (by positivity)]
    linarith
  linarith [(div_lt_iff₀ hz).mp hk]

theorem valid_oracle {k d : ℕ} {η ζ : ℝ} (hd : Local.DegreeLE G d) (hη : 0 < η)
    (hk : 4*(d:ℝ) + k * (4*d*η + 4 / ((k:ℝ)+1)) ≤ 2 * ζ * k) :
    Valid G (oracle G k) (8*k+2) η ζ := by
  refine ⟨?_,?_,?_⟩
  · rintro ⟨t,π⟩ A i j _ _ he
    exact (label_radius G A k π t.val he).mono (by omega)
  · rintro ⟨t,π⟩ A Z i h
    exact ⟨h _ close_refl,block_eq G A k π t.isLt h⟩
  intro A hs
  unfold Seed oracle
  rw [Fintype.sum_prod_type,Fintype.card_prod,Fintype.card_fin,Nat.cast_mul]
  rw [Fin.sum_univ_eq_sum_range (fun t => ∑ π : Rank n, cut G A (labels G k π t A)) k]
  exact (range_cost G A hd k k hη.le hs).trans
    ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hk (Nat.cast_nonneg _))
      (Nat.cast_nonneg _)).trans_eq (by ring))
end
end Transition.Part

namespace Transition
open Part P8Hardcore

def Lemma101 : Prop :=
  ∀ d : ℕ, 3 ≤ d → ∀ ζ : ℝ, 0 < ζ →
    ∃ (η : ℝ) (k r : ℕ), 0 < η ∧ 0 < k ∧ ∀ n (G : Graph n),
      Local.DegreeLE G d → ∃ L : Oracle k n, Valid G L r η ζ

theorem lemma101_proved : Lemma101 := by
  intro d hd ζ hz
  obtain ⟨η,k,hη,hk,hb⟩ := large_rounds hz hd
  exact ⟨η,k,8*k+2,hη,hk,fun _ G hG => ⟨oracle G k,valid_oracle G hG hη hb⟩⟩
end Transition
#print axioms Transition.lemma101_proved
