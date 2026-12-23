import Transition.GeometryVacancyRange

namespace Transition.Vacancy
noncomputable section
open P8Hardcore Real Finset Classical
variable {n d : ℕ} {G : Graph n} {H : Finset (Fin n)} {w : Fin n → ℝ}

/-- The bookkeeping of slot_bounds extends to fields up to one. -/
theorem r_slot_bounds (hd : 0 < d) (hH : H.card < n)
    (hw : ∀ i, 0 ≤ w i ∧ w i ≤ 1) (hs : ∀ i ∉ H, w i = 0) :
    let t := (n-H.card:ℝ)*(d*slotMass G d H w)
    n*(mass d w-1/(d:ℝ)^2)-cutCount G H H ≤ t ∧ t ≤ n*mass d w := by
  intro t
  letI : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp (by omega)
  have hn : 0 ≤ (n:ℝ) := Nat.cast_nonneg _
  have hh := rounded_mass w hd (fun i => (hw i).1)
  rw [Fintype.card_fin,mul_sub] at hh
  have h₁ : 0 ≤ mass d w-mass d (rounded d ∘ w) ∧
      mass d w-mass d (rounded d ∘ w) ≤ 1/(d:ℝ)^2 := hh
  have h₂ : ∑ i ∈ univ \ H, rounded d (w i) = 0 :=
    sum_eq_zero (fun i hi => by simp [hs i (mem_sdiff.mp hi).2,rounded])
  have h₃ : 0 ≤ ∑ i ∈ H, (degreeInto G H i:ℝ)*rounded d (w i) :=
    sum_nonneg (fun i _ => mul_nonneg (Nat.cast_nonneg _) (rounded_bounds hd (hw i).1).1)
  have h₄ : ∑ i ∈ H, (degreeInto G H i:ℝ)*rounded d (w i) ≤ cutCount G H H := by
    rw [expand_cut_sum]
    exact sum_le_sum (fun i _ => mul_le_of_le_one_right (Nat.cast_nonneg _)
      ((rounded_bounds hd (hw i).1).2.1.trans ((hw i).2.trans (by norm_num))))
  unfold t
  rw [slot_eq hd hH,h₂,mul_zero,sub_zero]
  constructor <;> linarith only [mul_le_mul_of_nonneg_left h₁.1 hn,
    mul_le_mul_of_nonneg_left h₁.2 hn,h₃,h₄]

theorem r_slot_nonneg (hd : 0 < d) (hG : ∀ i, (G.neighborSet i).ncard = d)
    (H : Finset (Fin n)) (hw : ∀ i, 0 ≤ w i ∧ w i ≤ 1) :
    0 ≤ slotMass G d H w := by
  unfold slotMass graphSlot
  exact div_nonneg (sum_nonneg (fun i _ => mul_nonneg
    (sub_nonneg.mpr (Nat.cast_le.mpr (degree_le hG H i))) (rounded_bounds hd (hw i).1).1))
    (by positivity)

theorem r_round_products {I : Type} (S : Finset I) (w : I → ℝ) (hd : 0 < d)
    (hw : ∀ i, 0 ≤ w i ∧ w i ≤ 1) :
    (∏ i ∈ S, (1-w i)) ≤ ∏ i ∈ S, (1-rounded d (w i)) ∧
    (∏ i ∈ S, (1-rounded d (w i))) ≤ (∏ i ∈ S, (1-w i))+S.card*(1/(d:ℝ)^3) := by
  have h₀ (i : I) : 0 ≤ 1-w i := sub_nonneg.mpr (hw i).2
  have h₁ (i : I) := rounded_bounds hd (hw i).1
  have h₂ (i : I) : 1-w i ≤ 1-rounded d (w i) := sub_le_sub le_rfl (h₁ i).2.1
  refine ⟨prod_le_prod (fun i _ => h₀ i) (fun i _ => h₂ i),?_⟩
  induction S using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [prod_insert hi,prod_insert hi,card_insert_of_not_mem hi,Nat.cast_add,Nat.cast_one]
    have hh : (∏ j ∈ s, (1-w j)) ≤ 1 :=
      prod_le_one (fun j _ => h₀ j) (fun j _ => sub_le_self _ (hw j).1)
    have hr := mul_le_mul_of_nonneg_left ih ((h₀ i).trans (h₂ i))
    have ha := mul_le_mul_of_nonneg_left hh (sub_nonneg.mpr (h₁ i).2.1)
    linarith only [hr,ha,(h₁ i).2.2,mul_nonneg (h₁ i).1
      (by positivity : 0 ≤ (s.card:ℝ)*(1/(d:ℝ)^3))]

theorem r_round_sum (hd : 0 < d) (hG : ∀ i, (G.neighborSet i).ncard = d)
    (H : Finset (Fin n)) (hw : ∀ i, 0 ≤ w i ∧ w i ≤ 1) :
    (∑ i : Outside H, vertexVacancy G w i.val) ≤
      ∑ i : Outside H, vertexVacancy G (rounded d ∘ w) i.val ∧
    (∑ i : Outside H, vertexVacancy G (rounded d ∘ w) i.val) ≤
      (∑ i : Outside H, vertexVacancy G w i.val)+Fintype.card (Outside H)*(1/(d:ℝ)^2) := by
  have h (i : Outside H) := r_round_products (univ.filter (G.Adj i.val)) w hd hw
  refine ⟨sum_le_sum (fun i _ => (h i).1),?_⟩
  rw [show (Fintype.card (Outside H):ℝ)*(1/(d:ℝ)^2) =
      ∑ _i : Outside H, 1/(d:ℝ)^2 by rw [sum_const,card_univ,nsmul_eq_mul],← sum_add_distrib]
  apply sum_le_sum
  intro i _
  refine (h i).2.trans (add_le_add le_rfl ?_)
  refine (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (degree_le hG univ i.val))
    (show 0 ≤ 1/(d:ℝ)^3 by positivity)).trans_eq ?_
  field_simp
  ring

end
end Transition.Vacancy
#print axioms Transition.Vacancy.r_slot_bounds
#print axioms Transition.Vacancy.r_round_sum
