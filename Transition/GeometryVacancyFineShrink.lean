import Transition.GeometryVacancyFineRamp
namespace Transition.Field.Fine
noncomputable section
open Real P8Hardcore Finset Classical Filter Vacancy
variable {n d : ℕ} {G : Graph n} {S T : Finset (Fin n)}
variable {l s θ : ℝ} {p : Fin n → ℝ} {H : Finset (Fin n)}
variable {a z : ℝ}

def down (z : ℝ) (p : Fin n → ℝ) (i : Fin n) := z*p i

theorem down_data (e : Supersolution G l p) (hz : 0 < z) (hz' : z ≤ 1) :
    Supersolution G l (down z p) := by
  have h₁ (i) : 0 < down z p i := mul_pos hz (e.sites i).1
  have h₂ (i) : down z p i ≤ p i := mul_le_of_le_one_left (e.sites i).1.le hz'
  refine ⟨⟨e.activity,e.bounded,fun i => ⟨h₁ i,(h₂ i).trans (e.sites i).2⟩,
    fun i j hij => (add_le_add (h₂ i) (h₂ j)).trans_lt (e.edges i j hij)⟩,?_⟩
  intro i
  have hh := z_order e.activity (h₁ i) (h₂ i) (by linarith [(e.range i).2] : p i < 1)
  have hu : 0 ≤ (p i-down z p i)/(p i+down z p i) :=
    div_nonneg (sub_nonneg.mpr (h₂ i)) (add_pos (e.sites i).1 (h₁ i)).le
  refine le_trans ?_ ((e.dominates i).trans (sub_nonneg.mp (hu.trans hh)))
  exact sum_le_sum fun j hj => phi_both (h₁ i).le (h₁ j).le (h₂ i) (h₂ j)
    (e.edges i j (mem_filter.mp hj).2)

def level (a : ℝ) (p : Fin n → ℝ) := univ.filter fun i => a < p i

theorem down_mass (e : Supersolution G l p)
    (hp : Concentrated d l p) (hz : 0 < z) (hz' : z*power d (-β) ≥ a) :
    z*(L d-0.1) ≤ B d (level a (down z p)) (down z p) := by
  let H := level (power d (-β)) p
  have hin (i) (hi : i ∈ H) : power d (-β)/2 ≤ p i := by
    linarith only [(e.sites i).1,(mem_filter.mp hi).2]
  have hout (i) (hi : i ∉ H) : p i ≤ power d (-β) :=
    le_of_not_gt fun h => hi (mem_filter.mpr ⟨mem_univ _,h⟩)
  have hs : H ⊆ level a (down z p) :=
    fun i hi => mem_filter.mpr ⟨mem_univ _,hz'.trans_lt
      (mul_lt_mul_of_pos_left (mem_filter.mp hi).2 hz)⟩
  refine (mul_le_mul_of_nonneg_left (hp H hin hout).1 hz.le).trans ?_
  rw [mass_eq,mass_eq,← mul_div_assoc,mul_sum]
  exact div_le_div_of_nonneg_right (sum_le_sum_of_subset_of_nonneg hs
    (fun i _ _ => mul_nonneg hz.le (e.sites i).1.le)) (by unfold N; positivity)

theorem down_saturation (r : Ready d β) (e : Supersolution G l p)
    (hp : Concentrated d l p) (hs : SaturationEvent d n G)
    (hθ : 0.4995 ≤ l/(1+l)) (hu : l/(1+l) ≤ 0.5001)
    (hz : 0.9999999 ≤ z) (hz' : z ≤ 1) (ha : power d (-β)/2 ≤ a)
    (ha' : a ≤ z*power d (-β)) :
    Saturated d (l/(1+l)) (level a (down z p)) (down z p) := by
  have hz₀ : 0 < z := by linarith
  refine hs _ _ (down_data e hz₀ hz') hθ hu _
    (fun i hi => ha.trans (mem_filter.mp hi).2.le) ?_ ?_
  · intro i hi
    exact (le_of_not_gt fun h => hi (mem_filter.mpr ⟨mem_univ _,h⟩)).trans
      (ha'.trans (mul_le_of_le_one_left (rpow_nonneg r.hp.le _) hz'))
  · refine le_trans ?_ (down_mass e hp hz₀ ha')
    exact le_trans (by linarith [r.logbig] : 0.9999994*L d ≤ 0.9999999*(L d-0.1))
      (mul_le_mul_of_nonneg_right hz (by linarith [r.logbig]))

end
end Transition.Field.Fine
#print axioms Transition.Field.Fine.down_saturation
