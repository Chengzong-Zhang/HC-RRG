import Transition.GeometryVacancyFineRateLog
import Transition.GeometryVacancyFineStrong
namespace Transition.Field.Fine.Rate
noncomputable section
open Real P8Hardcore Finset Classical Filter Vacancy
variable {n d : ℕ} {G : Graph n} {S T : Finset (Fin n)}
variable {l s θ : ℝ} {p : Fin n → ℝ} {H : Finset (Fin n)}
variable {a b r γ : ℝ}

theorem height (h : Supersolution G l p) {i : Fin n} (hi : a ≤ p i) (ha : 0 < a) :
    z l (p i) ≤ log (1.05/a) := by
  have hp := (h.sites i).1
  have hq : 0 < 1-p i := by linarith [(h.range i).2]
  have hl := h.activity
  apply log_le_log (by positivity)
  rw [div_le_div_iff₀ hp ha]
  linarith only [hi,mul_le_mul_of_nonneg_right h.bounded ha.le,mul_pos (mul_pos hl hp) ha]

theorem height_power (hd : 0 < d) (h : Supersolution G l p) {i : Fin n}
    (hi : power d (-γ)/2 ≤ p i) :
    z l (p i) ≤ γ*L d+2 := by
  have hp : 0 < (d:ℝ) := by positivity
  have hm : 0 < power d (-γ) := rpow_pos_of_pos hp _
  refine (height h hi (by positivity)).trans ?_
  rw [show 1.05/(power d (-γ)/2) = 2.1/power d (-γ) by ring,log_div (by norm_num) hm.ne',
    power,log_rpow hp,L]
  linarith only [log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2.1)]

theorem cross_height (h : Supersolution G l p) (ha : 0 ≤ a) (hb : b ≤ phi 0 a)
    (hs : ∀ i ∈ S, a ≤ p i) (i : Fin n) :
    b*(∑ j ∈ S, adjacencyEntry G j i) ≤ z l (p i) := by
  have h₀ : branch G p i = ∑ j, adjacencyEntry G j i*phi (p i) (p j) := by
    simp only [branch,neighbors,adjacencyEntry,G.adj_comm _ i,ite_mul,one_mul,zero_mul,← sum_filter]
  refine le_trans ?_ (h.dominates i)
  rw [h₀,mul_sum]
  refine (sum_le_sum (g:=fun j => adjacencyEntry G j i*phi (p i) (p j)) ?_).trans
    (sum_le_sum_of_subset_of_nonneg (subset_univ _) ?_)
  · intro j hj
    dsimp only
    rw [mul_comm]
    unfold adjacencyEntry
    split
    · rename_i he
      exact mul_le_mul_of_nonneg_left (hb.trans (phi_both le_rfl ha (h.sites i).1.le
        (hs j hj) (h.edges i j he.symm))) zero_le_one
    simp
  · intro j _ _
    unfold adjacencyEntry
    split
    · rename_i he
      exact mul_nonneg zero_le_one ((h.sites j).1.le.trans
        (phi_lower (h.sites i).1.le (h.sites j).1.le (h.edges i j he.symm)))
    simp

theorem cross (h : Supersolution G l p) (ha : 0 ≤ a) (hb : b ≤ phi 0 a) (hb' : 0 < b)
    (hs : ∀ i ∈ S, a ≤ p i) (ht : ∀ i ∈ T, z l (p i) ≤ b*(r*L d)) :
    cutCount G S T/N n d ≤ r*L d*(T.card/N n d) := by
  rw [cutCount,sum_comm,← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (by unfold N; positivity)
  refine (sum_le_sum (g:=fun _ => r*L d) ?_).trans_eq (by rw [sum_const,nsmul_eq_mul,mul_comm])
  exact fun i hi => le_of_mul_le_mul_left ((cross_height h ha hb hs i).trans (ht i hi)) hb'

theorem first_cross (h : Supersolution G l p) (hL : 100000000 ≤ L d)
    (ht : ∀ i ∈ T, 0.00001 ≤ p i) :
    cutCount G (strong p) T/N n d ≤ 0.00001*L d*(T.card/N n d) := by
  refine cross h (by norm_num : (0:ℝ) ≤ 0.35) (b:=0.43) ?_ (by norm_num)
    (fun i hi => (mem_filter.mp hi).2.le) ?_
  · rw [phi,sub_zero,div_one,show (1-0.35:ℝ) = 0.65 by norm_num]
    exact log_65
  intro i hi
  refine (height h (ht i hi) (by norm_num)).trans ?_
  rw [show (1.05/0.00001:ℝ)=105000 by norm_num]
  linarith only [log_105000,hL]

theorem other_cross (h : Supersolution G l p) (hL : 100000000 ≤ L d)
    (hd : 0 < d) (hs : ∀ i ∈ S, 0.498 ≤ p i)
    (ht : ∀ i ∈ T, power d (-γ)/2 ≤ p i) (hh : γ+0.00001 ≤ 0.689*r) :
    cutCount G S T/N n d ≤ r*L d*(T.card/N n d) := by
  refine cross h (by norm_num : (0:ℝ) ≤ 0.498) (b:=0.689) ?_ (by norm_num) hs ?_
  · rw [phi,sub_zero,div_one,show (1-0.498:ℝ) = 0.502 by norm_num]
    exact log_502
  intro i hi
  refine (height_power hd h (ht i hi)).trans ?_
  linarith only [mul_le_mul_of_nonneg_right hh (by linarith : 0 ≤ L d),hL]

end
end Transition.Field.Fine.Rate
#print axioms Transition.Field.Fine.Rate.other_cross

