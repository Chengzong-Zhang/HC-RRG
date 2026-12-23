import Transition.GeometryVacancyFineNearExterior
namespace Transition.Field.Fine.Refined
noncomputable section
open Real P8Hardcore Finset Classical Filter Vacancy
variable {n d : ℕ} {G : Graph n} {S T : Finset (Fin n)}
variable {l s θ : ℝ} {p : Fin n → ℝ} {H : Finset (Fin n)}
variable {a b t u v D : ℝ}


theorem avg_helper (z : ℝ) : z/N n d = d*(z/n) := by
  unfold N
  simp only [div_eq_mul_inv,mul_inv_rev,inv_inv]
  ring

namespace Scene
variable (W : Scene d G l s H p)
include W


theorem crop_eq {i : Fin n} (hi : i ∉ H) (hb : ¬bad d G p i) :
    crop d G H p i = raw G H (high (· ∈ H) p) i := by
  let w := high (· ∈ H) p
  have hw (j) := high_range (· ∈ H) W.e.range j
  have hx (j) : 0 < 1-w j := by unfold w; linarith only [(hw j).2]
  have hdeg : 0.36*L d ≤ (degreeInto G (top p) i:ℝ) :=
    le_of_not_gt fun h => hb ⟨fun h => hi (W.covers h),h⟩
  let T := (top p).filter (G.Adj i)
  have hT : T ⊆ neighbors G i := fun j hj =>
    mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hj).2⟩
  have h₁ : 0.689*(T.card:ℝ) ≤ ∑ j ∈ neighbors G i, -log (1-w j) := by
    refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg hT (fun j _ _ =>
      neg_nonneg.mpr (Real.log_nonpos (hx j).le (sub_le_self _ (hw j).1))))
    rw [mul_comm,← nsmul_eq_mul,← sum_const]
    apply sum_le_sum
    intro j hj
    have ht := (mem_filter.mp hj).1
    have hh : w j = p j := if_pos (W.covers ht)
    exact Rate.log_502.trans (neg_le_neg (log_le_log (hx j) (by
      rw [hh]; linarith only [(mem_filter.mp ht).2])))
  apply min_eq_left
  rw [raw,if_pos hi]
  change (∏ j ∈ neighbors G i, (1-w j)) ≤ power d (-0.247)
  rw [power,← log_le_log_iff (prod_pos fun j _ => hx j) (rpow_pos_of_pos W.q.hp _),
    log_prod _ (fun j => 1-w j) (fun j _ => (hx j).ne'),log_rpow W.q.hp,show log (d:ℝ) = L d by rfl]
  rw [sum_neg_distrib] at h₁
  change _ ≤ (T.card:ℝ) at hdeg
  linarith only [h₁,hdeg,W.q.hl]

theorem crop_mean :
    |avg d (crop d G H p)-d*exp (-B d H p)| ≤ power d (-0.243) ∧
    avg d (fun i => (crop d G H p i)^2) ≤ power d (-0.492) := by
  have h := W.tests (empty_subset (top p))
  unfold avg
  rw [avg_helper,avg_helper]
  exact ⟨h.1,h.2.1⟩

theorem above {i : Fin n} (hi : i ∉ H) (hb : ¬bad d G p i) :
    p i ≤ l*crop d G H p i := by
  rw [W.crop_eq hi hb]
  have hx := low_equation W.e W.q W.low i hi
  have hn : 0 ≤ row G (Field.low (· ∈ H) p) i := sum_nonneg (fun j _ => (W.m_bounds j).1)
  have hp := (W.e.sites i).1
  have h := log_nonneg_iff (div_pos (mul_pos W.e.activity hx.1) hp)
  exact (one_le_div hp).mp (h.mp (hn.trans (sub_nonneg.mp hx.2.1)))


end Scene
end
end Transition.Field.Fine.Refined

#print axioms Transition.Field.Fine.Refined.Scene.crop_eq
#print axioms Transition.Field.Fine.Refined.Scene.above

