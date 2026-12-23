import Transition.SmallActivityProjection
namespace Transition.Local
open P8Hardcore Finset
noncomputable section
open Classical
set_option maxHeartbeats 600000
variable {V : Type} [Fintype V] (G : SimpleGraph V) (u : V → ℝ)

def eAt (g : Field G) (X : State G) := ∑ i, u i * g i X ^ 2

def skew (g : Field G) (X : State G) (i j : V) :=
  if i ≠ j ∧ ¬ G.Adj i j then
    birthGradient G (g i) j X - birthGradient G (g j) i X else 0

def squareAt (g : Field G) (X : State G) (i j : V) :=
  u i * u j * (skew G g X i j)^2 / 2

def cAt (g : Field G) (X : State G) := ∑ i, ∑ j, squareAt G u g X i j

def raw (f : State G → ℝ) := ∑ X, weight G u X * f X

theorem raw_eq (hu : ∀ i, 0 < u i) (f : State G → ℝ) :
    raw G u f = partition G u * mean (hardCore G u) f := by
  unfold raw mean
  rw [mul_sum]
  refine sum_congr rfl fun X _ => ?_
  unfold hardCore
  rw [← mul_assoc,mul_div_cancel₀ _ (partition_pos G u (fun i => (hu i).le)).ne']

theorem raw_E (hu : ∀ i, 0 < u i) (g : Field G) :
    raw G u (eAt G u g) = partition G u * E G u g := by
  rw [raw_eq G u hu]
  simp only [mean,eAt,E,mul_sum]
  rw [sum_comm]

theorem raw_curl (hu : ∀ i, 0 < u i) {g : Field G} (hg : Legal G g) :
    raw G u (cAt G u g) = partition G u * curl G u g := by
  rw [raw_eq G u hu]
  congr 1
  have he (X i j) : squareAt G u g X i j = curlTerm G u (liftField G g) X i j := by
    unfold squareAt skew curlTerm dif
    rw [recover G hg]
    split <;> simp
  simp only [mean,cAt,he,curl,fieldSum,mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_comm

omit [Fintype V] in
theorem skew_zero {g : Field G} (hg : Legal G g) (X : State G) (i j : V)
    (h : ¬(i ≠ j ∧ ¬G.Adj i j ∧ Available G X i ∧ Available G X j)) :
    skew G g X i j = 0 := by
  unfold skew
  split
  · next h' =>
      by_cases hi : Available G X i
      · have hj : ¬ Available G X j := fun e => h ⟨h'.1,h'.2,hi,e⟩
        have hj' : ¬Available G (insertState G X i hi) j :=
          fun e => hj ((available_insert_iff G X i j hi).mp e).2.2
        simp [birthGradient,hj,hi,hg j _ hj',hg j _ hj]
      by_cases hj : Available G X j
      · have hi' : ¬Available G (insertState G X j hj) i :=
          fun e => hi ((available_insert_iff G X j i hj).mp e).2.2
        simp [birthGradient,hj,hi,hg i _ hi',hg i _ hi]
      simp [birthGradient,hj,hi]
  · rfl

omit [Fintype V] in
theorem residual_legal {g : Field G} (hg : Legal G g) (f : State G → ℝ) :
    Legal G (g - birthGradient G f) := by
  intro i X h
  simp [birthGradient,h,hg i X h]

omit [Fintype V] in
theorem skew_residual (g : Field G) (f : State G → ℝ) (X : State G) (i j : V) :
    skew G (g - birthGradient G f) X i j = skew G g X i j := by
  have he (i j) : birthGradient G ((g - birthGradient G f) i) j X =
      birthGradient G (g i) j X - birthGradient G (birthGradient G f i) j X := by
    by_cases hj : Available G X j <;> simp [birthGradient,hj] <;> ring
  unfold skew
  split
  · next h =>
    rw [he,he,mixed_commute G f i j h.1 h.2]
    ring
  · rfl

omit [Fintype V] in
theorem square_nonneg (hu : ∀ i, 0 < u i) (g : Field G) (X : State G) (i j) :
    0 ≤ squareAt G u g X i j :=
  div_nonneg (mul_nonneg (mul_pos (hu i) (hu j)).le (sq_nonneg _)) (by norm_num)

omit [Fintype V] in
theorem square_symm (g : Field G) (X : State G) (i j) :
    squareAt G u g X i j = squareAt G u g X j i := by
  have h : skew G g X i j = -skew G g X j i := by
    unfold skew
    by_cases h : i ≠ j ∧ ¬G.Adj i j
    · rw [if_pos h,if_pos (show j ≠ i ∧ ¬G.Adj j i from ⟨h.1.symm,fun e => h.2 e.symm⟩)]
      ring
    rw [if_neg h,if_neg (show ¬(j ≠ i ∧ ¬G.Adj j i) from fun a =>
      h ⟨a.1.symm,fun e => a.2 e.symm⟩),neg_zero]
  rw [squareAt,squareAt,h,neg_sq,mul_comm (u i)]

theorem column_cost (hu : ∀ i, 0 < u i) (g : Field G) (X : State G) (v : V) :
    (∑ i, u i * u v * (skew G g X i v)^2) ≤ cAt G u g X := by
  let S := squareAt G u g X
  have hp := square_nonneg G u hu g X
  have hd : S v v = 0 := by simp [S,squareAt,skew]
  have h : (∑ i, S i v) + ∑ j, S v j ≤ cAt G u g X := by
    unfold cAt
    rw [← sum_erase_add _ _ (mem_univ v)]
    conv_rhs => rw [← sum_erase_add _ _ (mem_univ v)]
    rw [hd,add_zero]
    exact add_le_add (sum_le_sum fun i _ => single_le_sum (fun j _ => hp i j) (mem_univ v)) le_rfl
  refine le_trans ?_ h
  rw [← sum_add_distrib]
  refine sum_le_sum fun i _ => ?_
  unfold S
  rw [square_symm G u g X v i,squareAt]
  linarith

end
end Transition.Local
