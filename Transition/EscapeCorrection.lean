import Transition.EscapeTelescope

namespace Transition.EscapeMarks
noncomputable section
open Real Finset Classical P8Hardcore
variable {n d : ℕ} (G : Graph n) (S B : Finset (Fin n)) (w : ℝ)

def rho (w : ℝ) := 1-w/(1+w)

theorem rho_id (hw : 0 ≤ w) : rho w = 1/(1+w) := by
  unfold rho; field_simp

theorem rho_bound (hw : 0 ≤ w) : |rho w| ≤ 1 := by
  rw [rho_id w hw,abs_of_nonneg (by positivity)]
  exact div_le_self zero_le_one (by linarith)

def coef (hw : 0 ≤ w) (v : Fin n) :=
  Classical.choose (split_product (freeAdj G S B v) (rho_bound w hw))

theorem coef_bound (hw : 0 ≤ w) (v i : Fin n) (X : Finset (Fin n)) :
    |coef G S B w hw v i X| ≤ 1 :=
  (Classical.choose_spec (split_product (freeAdj G S B v) (rho_bound w hw))).1 i X

def correction (hw : 0 ≤ w) (T : Finset (Fin n) → Fin n → ℝ)
    (i : Fin n) (X : Finset (Fin n)) :=
  ∑ v ∈ candidates G S true B,
    if i ∈ freeAdj G S B v then T B v * coef G S B w hw v i X else 0

theorem correction_zero (hw : 0 ≤ w) (T : Finset (Fin n) → Fin n → ℝ)
    {i : Fin n} (hi : i ∉ classSet G S B 0) (X : Finset (Fin n)) :
    correction G S B w hw T i X = 0 :=
  sum_eq_zero fun _ _ => if_neg (fun h => hi (mem_filter.mp h).1)

theorem nbr_bound (hG : ∀ i, (G.neighborSet i).ncard ≤ d)
    (i : Fin n) (A : Finset (Fin n)) (h : ∀ v ∈ A, G.Adj i v) :
    A.card ≤ d := by
  have he : (↑(univ.filter (G.Adj i)) : Set (Fin n)) = G.neighborSet i := by ext; simp
  have hb := hG i
  rw [← he,Set.ncard_coe_Finset] at hb
  exact (card_le_card (show A ⊆ univ.filter (G.Adj i) from fun v hv =>
    mem_filter.mpr ⟨mem_univ _,h v hv⟩)).trans hb

theorem correction_bound (hw : 0 ≤ w) (T : Finset (Fin n) → Fin n → ℝ)
    {M : ℝ} (hM : 0 ≤ M) (ht : ∀ U v, |T U v| ≤ M)
    (hG : ∀ i, (G.neighborSet i).ncard ≤ d) (i : Fin n) (X : Finset (Fin n)) :
    |correction G S B w hw T i X| ≤ (d:ℝ)*M := by
  unfold correction
  rw [← sum_filter]
  let A := (candidates G S true B).filter (fun v => i ∈ freeAdj G S B v)
  have hA : A.card ≤ d := nbr_bound G hG i A fun _ hv =>
    (mem_filter.mp (mem_filter.mp hv).2).2.symm
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _ ∈ A, M := by
      refine sum_le_sum fun v _ => ?_
      rw [abs_mul]
      exact (mul_le_of_le_one_right (abs_nonneg _) (coef_bound G S B w hw v i X)).trans (ht B v)
    _ ≤ _ := by
      rw [sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hA) hM

theorem correction_sum (hw : 0 ≤ w) (T : Finset (Fin n) → Fin n → ℝ)
    (X : Finset (Fin n)) :
    (∑ i, (vacant X i-rho w)*correction G S B w hw T i (X.erase i)) =
      ∑ v ∈ candidates G S true B, T B v *
        ((∏ i ∈ freeAdj G S B v, vacant X i) - rho w^(freeAdj G S B v).card) := by
  unfold correction
  simp only [mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro v _
  have he := (Classical.choose_spec
    (split_product (freeAdj G S B v) (rho_bound w hw))).2 X
  rw [he,mul_sum]
  simp only [mul_ite,mul_zero]
  rw [← sum_filter,filter_mem_eq_inter,univ_inter]
  exact sum_congr rfl fun i _ => by unfold coef; ring

def signedEdge (F : Fin n → State G → ℝ) (i : Fin n) (X : State G) :=
  (if i ∈ X.val then F i X else 0) -
    (if h : Available G X i then w*F i (insertState G X i h) else 0)

def inside (hw : 0 ≤ w) (T : Finset (Fin n) → Fin n → ℝ) (i : Fin n) (X : State G) :=
  -rho w*correction G S (X.val \ S) w hw T i (X.val.erase i)

theorem inside_edge (hS : G.IsIndepSet (S : Set (Fin n)))
    (hw : 0 ≤ w) (T : Finset (Fin n) → Fin n → ℝ) (i : Fin n) (X : State G) :
    signedEdge G w (inside G S w hw T) i X =
      (vacant X.val i-rho w)*correction G S (X.val \ S) w hw T i (X.val.erase i) := by
  by_cases hi : i ∈ classSet G S (X.val \ S) 0
  · have hs := (mem_filter.mp hi).1
    by_cases hx : i ∈ X.val
    · simp only [signedEdge,inside,if_pos hx,dif_neg (show ¬Available G X i from fun h => h.1 hx),
        vacant,sub_zero,zero_sub]
    · have ha := (available_free G S hS X hi).mpr hx
      have he : (insertState G X i ha).val \ S = X.val \ S := by
        ext v
        by_cases h : v=i <;> simp [insertState,h,hs]
      have hh : (insertState G X i ha).val.erase i = X.val.erase i := by
        ext j
        by_cases h : j=i <;> simp [insertState,h,hx]
      simp only [signedEdge,inside,if_neg hx,dif_pos ha,vacant,he,hh,rho_id w hw]
      field_simp
      <;> ring
  · have h₁ := correction_zero G S (X.val \ S) w hw T hi (X.val.erase i)
    simp only [signedEdge,inside,h₁,mul_zero,ite_self,zero_sub]
    split
    · rename_i ha
      have h₂ : i ∉ classSet G S ((insertState G X i ha).val \ S) 0 := by
        intro h
        have hs := (mem_filter.mp h).1
        have he : (insertState G X i ha).val \ S = X.val \ S := by
          ext v
          by_cases h : v=i <;> simp [insertState,h,hs]
        rw [he] at h
        exact hi h
      rw [correction_zero G S _ w hw T h₂]
      ring
    · simp

end
end Transition.EscapeMarks
#print axioms Transition.EscapeMarks.inside_edge
#print axioms Transition.EscapeMarks.correction_sum
