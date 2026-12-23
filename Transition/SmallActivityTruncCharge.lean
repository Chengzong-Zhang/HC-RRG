import Transition.SmallActivityTruncate
namespace Transition.Trunc
open P8Hardcore Finset Real Part Amp Local
noncomputable section
open Classical
set_option maxHeartbeats 800000
variable {n : ℕ} (G : Graph n) (u : Fin n → ℝ) (g : Field G) (R : ℕ)

theorem charge {d : ℕ} (hd : DegreeLE G d) (hu : ∀ i, 0 < u i)
    (hx : ∀ i, u i ≤ 1.05) (hg : Legal G g) :
    (∑ i, ∑ j ∈ ball G R i, siteCost G u (weightedField G u g i) j) ≤
      Ht G u g R + 1.05*((d:ℝ)+1) * E G u g := by
  rw [Ht_ball,state_E]
  have he : mean (hardCore G u) (Q G u g) =
      ∑ i, mean (hardCore G u) (fun X => mass G u g X i) := by
    simp only [Q,mean,mul_sum]
    rw [sum_comm]
  rw [he,mul_sum,← sum_add_distrib]
  refine sum_le_sum fun i _ => ?_
  let A := univ.filter (fun j => i = j ∨ G.Adj i j)
  let M := mean (hardCore G u) (fun X => mass G u g X i)
  have hm : 0 ≤ M := sum_nonneg fun X _ =>
    mul_nonneg (hardCore_pos G u hu X).le (mass_nonneg G u g X hu i)
  have hc : A.card ≤ d+1 := by
    have hs : A ⊆ insert i (univ.filter (G.Adj i)) := by
      intro j hj
      rcases (mem_filter.mp hj).2 with e|e
      · exact mem_insert.mpr (.inl e.symm)
      · exact mem_insert.mpr (.inr (mem_filter.mpr ⟨mem_univ _,e⟩))
    exact (card_le_card hs).trans ((card_insert_le _ _).trans
      (Nat.add_le_add_right (deg_bound G univ hd i) _))
  have hs : (∑ j ∈ ball G R i, if i = j ∨ G.Adj i j then 1.05*M else 0) ≤
      1.05*((d:ℝ)+1)*M := by
    rw [← sum_filter,sum_const,nsmul_eq_mul,mul_left_comm,mul_assoc (1.05:ℝ) ((d:ℝ)+1)]
    have hc' := (card_le_card (filter_subset_filter (fun j => i = j ∨ G.Adj i j)
      (subset_univ (ball G R i)))).trans hc
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (by exact_mod_cast hc') hm) (by norm_num : (0:ℝ) ≤ 1.05)
  refine le_trans ?_ (add_le_add le_rfl hs)
  rw [← sum_add_distrib]
  refine sum_le_sum fun j _ => ?_
  rw [site_birth G u hu]
  have h := sum_le_sum (s:=univ) fun X _ => mul_le_mul_of_nonneg_left
    (neighbor_difference G u g hu hx hg i j X) (hardCore_pos G u hu X).le
  refine h.trans_eq ?_
  by_cases h' : i = j ∨ G.Adj i j <;>
    simp [h',mean,mul_add,sum_add_distrib,mul_left_comm (hardCore G u _) (1.05:ℝ),M,mass,mul_sum]
end
end Transition.Trunc
#print axioms Transition.Trunc.charge
