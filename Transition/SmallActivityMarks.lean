import Transition.SmallActivityAngularIMS
namespace Transition.Spread
open P8Hardcore Finset Real Part Amp Local
noncomputable section
open Classical
set_option maxHeartbeats 800000
variable {n : ℕ} (G : Graph n) (u : Fin n → ℝ) (g : Field G) (R : State G → ℝ)

theorem ball_card {d : ℕ} (hd : DegreeLE G d) (i : Fin n) (k : ℕ) :
    (ball G k i).card ≤ (d+1)^k := by
  induction k with
  | zero =>
    have h : ball G 0 i ⊆ {i} := by
      intro j hj
      obtain ⟨p,hp⟩ := (mem_filter.mp hj).2
      cases p with
      | nil => simp
      | cons => simp at hp
    exact (card_le_card h).trans (by simp)
  | succ k ih =>
    have hs : ball G (k+1) i ⊆
        (ball G k i).biUnion (fun j => insert j (Part.N G univ j)) := by
      intro j hj
      obtain ⟨p,hp⟩ := (Close.symm ((mem_filter.mp hj).2))
      cases p with
      | nil => exact mem_biUnion.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,close_refl⟩,mem_insert_self _ _⟩
      | @cons a b c h p =>
        have hh : Close G k b i := ⟨p,by simpa using hp⟩
        exact mem_biUnion.mpr ⟨b,mem_filter.mpr ⟨mem_univ _,hh.symm⟩,
          mem_insert_of_mem (mem_filter.mpr ⟨mem_univ _,h.symm⟩)⟩
    refine ((card_le_card hs).trans card_biUnion_le).trans ?_
    refine (sum_le_sum (fun j _ => (card_insert_le j (Part.N G univ j)).trans
      (Nat.add_le_add_right (deg_bound G univ hd j) 1))).trans ?_
    rw [sum_const,smul_eq_mul,pow_succ]
    exact Nat.mul_le_mul_right _ ih

def Diffuse (M : ℝ) := ∀ X i, mass G u g X i ≤ M*(R X)^2/n
def mark (i : Fin n) (X : State G) := g i X / R X
def z (i : Fin n) (X : State G) := √n * mark G g R i X

theorem restore (hu : ∀ i, 0 < u i) {M : ℝ} (hf : Diffuse G u g R M)
    (X : State G) (i : Fin n) : R X * mark G g R i X = g i X := by
  rw [mark]
  by_cases h : R X = 0
  · have hh := hf X i
    simp only [mass,h,ne_eq,not_false_eq_true,zero_pow (by decide : 2 ≠ 0),
      mul_zero,zero_div] at hh
    rw [h,zero_mul]
    exact (sq_eq_zero_iff.mp (le_antisymm (nonpos_of_mul_nonpos_right hh (hu i))
      (sq_nonneg _))).symm
  rw [mul_div_cancel₀ _ h]

theorem mark_bound {M : ℝ} (hM : 0 ≤ M) (hf : Diffuse G u g R M)
    (X : State G) (i : Fin n) : u i * mark G g R i X ^ 2 ≤ M / n := by
  rw [mark,div_pow,← mul_div_assoc]
  by_cases h : R X = 0
  · rw [h,zero_pow (by decide : 2 ≠ 0),div_zero]
    positivity
  rw [div_le_iff₀ (sq_pos_of_ne_zero h),div_mul_eq_mul_div]
  exact hf X i

theorem z_bound {M : ℝ} (hM : 0 ≤ M) (hf : Diffuse G u g R M)
    (X : State G) (i : Fin n) : u i * z G g R i X ^ 2 ≤ M := by
  rw [z,mul_pow,sq_sqrt (Nat.cast_nonneg _),mul_left_comm]
  have hn : 0 < n := (Nat.zero_le _).trans_lt i.isLt
  exact (mul_le_mul_of_nonneg_left (mark_bound G u g R hM hf X i)
    (Nat.cast_nonneg _)).trans_eq (mul_div_cancel₀ _ (by positivity))

theorem weighted_adj (hu : ∀ i, 0 < u i) {M : ℝ} (hf : Diffuse G u g R M)
    (X : State G) (i j : Fin n) :
    R X ^ 2 * (u i * u j * (z G g R i X * z G g R j X)) =
      n * adjProd G u g X i j := by
  unfold adjProd z
  rw [← restore G u g R hu hf X i,← restore G u g R hu hf X j]
  conv_rhs => arg 1; rw [← sq_sqrt (Nat.cast_nonneg n : (0:ℝ) ≤ n)]
  ring
end
end Transition.Spread
#print axioms Transition.Spread.ball_card
#print axioms Transition.Spread.weighted_adj
