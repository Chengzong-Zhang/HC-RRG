import Transition.GeometryVacancyFieldGood
namespace Transition.Field
noncomputable section
open Real P8Hardcore Finset Classical Filter Vacancy
variable {C l β : ℝ} {n d : ℕ} {G : Graph n} {H : Finset (Fin n)} {p : Fin n → ℝ}

theorem trim_mass (e : Equations G l p) (hN : 1 ≤ N n d)
    {V : Finset (Fin n)} (hv : V ⊆ H) (hh : (V.card:ℝ) ≤ 2*(y d β*N n d)) :
    B d H p ≤ B d (H \ V) p+2*y d β := by
  have hN' : 0 < N n d := by linarith
  have hs := high_mass (p:=p) (d:=d) (H \ V) V sdiff_disjoint (sdiff_union_of_subset hv)
  have ht := high_mass (p:=p) (d:=d) (H \ V) ∅ (by simp) (by simp : (H \ V) ∪ ∅ = H \ V)
  have h₀ : (∑ i ∈ V, p i) ≤ V.card := by
    refine (sum_le_sum (s:=V) (g:=fun _ => (1:ℝ)) (fun i _ => ?_)).trans_eq (by simp)
    exact (e.range i).2.trans (by norm_num)
  rw [← hs,← ht,sum_empty,add_zero,add_div]
  exact add_le_add le_rfl ((div_le_iff₀ hN').mpr (by linarith only [h₀,hh]))

theorem trim_T (hC : 1 ≤ C) (hN : 1 ≤ N n d)
    {T : Finset (Fin n)} (ht : T ⊆ H) (hs : (H.card:ℝ) ≤ 10*N n d*L d)
    (hp : ∀ i ∈ T, p i ≤ 2*jointSmall C) :
    (∑ i ∈ T, p i)/N n d ≤ 0.001*L d := by
  have hN' : 0 < N n d := by linarith
  have ha : jointSmall C ≤ 0.000001 := (div_le_iff₀ (by linarith : 0 < C+1)).mpr (by linarith)
  have hcard : (T.card:ℝ) ≤ H.card := Nat.cast_le.mpr (card_le_card ht)
  have h₁ := sum_le_sum hp
  rw [sum_const,nsmul_eq_mul] at h₁
  rw [div_le_iff₀ hN']
  linarith only [h₁,hcard,hs,mul_le_mul_of_nonneg_left ha (Nat.cast_nonneg (α:=ℝ) T.card),
    Nat.cast_nonneg (α:=ℝ) T.card]

end
end Transition.Field
#print axioms Transition.Field.trim_mass
#print axioms Transition.Field.trim_T

