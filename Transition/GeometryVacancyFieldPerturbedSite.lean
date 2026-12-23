import Transition.GeometryVacancyFieldPerturbedCharge
import Transition.GeometryVacancyFieldLoss
namespace Transition.Field
noncomputable section
open Real P8Hardcore Finset Classical Filter Vacancy
variable {C l β : ℝ} {n d : ℕ} {G : Graph n} {H : Finset (Fin n)} {p : Fin n → ℝ}

variable {p₀ : ℝ}
namespace Perturbed
variable (a : Perturbed d β G l p H p₀)
include a

theorem theta_bounds : 0 ≤ l/(1+l) ∧ l/(1+l) ≤ 0.514 := by
  have hl := a.eqs.activity
  exact ⟨by positivity,(div_le_iff₀ (by positivity)).mpr (by linarith [a.eqs.bounded])⟩

theorem high_solo {i : Fin n} (hi : i ∈ SoloHits G H) :
    row G (residualHigh H p p₀) i ≤ 2*power d (-β)-log (1-l/(1+l)) := by
  have hh : (H.filter (G.Adj i)).card = 1 := (mem_filter.mp hi).2.2
  have h₀ : row G (residualHigh H p p₀) i =
      ∑ j ∈ H.filter (G.Adj i), (phi p₀ (p j)-phi p₀ p₀) := by
    simp only [row,residualHigh,high,neighbors,← sum_filter,filter_filter]
    congr 1
    ext j
    simp [and_comm]
  obtain ⟨j,hj⟩ := card_eq_one.mp hh
  rw [h₀,hj,sum_singleton]
  have hp := (a.eqs.range j).1
  have hq := (a.eqs.range j).2
  have h₁ := (phi_cost a.ref.1.le a.tiny_ref hp.le hq).2
  have h₂ := log_le_log (by linarith [a.theta_bounds.2] : 0 < 1-l/(1+l))
    (sub_le_sub_left (a.eqs.sites j).2 1)
  rw [show phi 0 (p j) = -log (1-p j) by simp [phi]] at h₁
  linarith only [h₁,h₂,a.scale.2.1,mul_le_mul_of_nonneg_left hq a.ref.1.le,a.base,a.ref.1]

theorem low_solo {i : Fin n} (hi : i ∉ H) :
    z l (p i) ≤ (∑ j ∈ neighbors G i, phi p₀ (p j))+6*L d*power d (-β)+2*mismatch G l p i := by
  have hp := (a.eqs.sites i).1
  have ht := a.out i hi
  have h₁ (j : Fin n) : phi (p i) (p j) ≤ phi p₀ (p j)+3*p i*p j := by
    obtain ⟨hq,hq'⟩ := a.eqs.range j
    linarith only [(phi_cost hp.le (ht.trans a.small_power) hq.le hq').2,
      (phi_cost a.ref.1.le a.tiny_ref hq.le hq').1]
  have h₂ := sum_le_sum (s:=neighbors G i) (fun j _ => h₁ j)
  rw [sum_add_distrib,← mul_sum] at h₂
  have h₃ := self_field_cost a.wide.toReady hp ht (by linarith [(a.eqs.range i).2])
    a.eqs.activity a.eqs.bounded
  have h₄ := mul_le_mul_of_nonneg_left (a.eqs.row_le i) hp.le
  unfold row at h₄
  have he : z l (p i)-branch G p i ≤ mismatch G l p i := le_abs_self _
  have h₅ : 3*p i*mismatch G l p i ≤ mismatch G l p i :=
    mul_le_of_le_one_left (abs_nonneg _) (by linarith only [ht,a.small_power])
  unfold branch at he
  linarith only [he,h₂,h₃,h₄,h₅]

theorem solo_site {i : Fin n} (hi : i ∈ controlled d β G H (residualLow H p p₀)) :
    (1-l/(1+l)-soloLoss d β)*p₀ ≤ p i+2*mismatch G l p i := by
  obtain ⟨hU,hu⟩ := mem_filter.mp hi
  have h₁ := a.high_solo hU
  have h₂ := a.low_solo (mem_filter.mp hU).2.1
  have hL : 0 < L d := by linarith [a.wide.hL]
  have he : 0 ≤ soloLoss d β := by unfold soloLoss power; positivity
  have h₃ : 0 ≤ mismatch G l p i := abs_nonneg _
  have h₄ : (1-l/(1+l)-(soloLoss d β+2*mismatch G l p i))*p₀ ≤ p i := by
    refine ratio_lower a.eqs.activity a.ref.1 (by linarith [a.tiny_ref]) (a.eqs.sites i).1
      a.theta_bounds.1 (by linarith [a.theta_bounds.2]) (by positivity) ?_
    unfold soloLoss
    linarith only [a.branch_shift i,h₁,h₂,(abs_le.mp hu).2]
  linarith only [h₄,h₃,mul_le_mul_of_nonneg_right a.tiny_ref h₃]

end Perturbed
end
end Transition.Field
#print axioms Transition.Field.Perturbed.solo_site

