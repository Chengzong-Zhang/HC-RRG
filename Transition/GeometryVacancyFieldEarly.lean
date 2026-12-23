import Transition.GeometryVacancyFieldMiddle
namespace Transition.Field
noncomputable section
open Real P8Hardcore Finset Classical Filter Vacancy
variable {C l β : ℝ} {n d : ℕ} {G : Graph n} {H : Finset (Fin n)} {p : Fin n → ℝ}

theorem early_size (r : Ready d β) (hn : 0 < n)
    (hin : ∀ i ∈ H, power d (-β)/2 ≤ p i) (hb : B d H p ≤ 0.986*L d) :
    (H.card:ℝ) ≤ 5*N n d*L d*power d β := by
  have hs := high_mass (d:=d) (p:=p) H ∅ (by simp) (by simp : H ∪ ∅ = H)
  rw [sum_empty,add_zero] at hs
  have hN : 0 < N n d := div_pos (Nat.cast_pos.mpr hn : 0 < (n:ℝ)) r.hp
  have h₁ := (div_le_iff₀ hN).mp (hs.le.trans hb)
  have h₂ := sum_le_sum (s:=H) hin
  rw [sum_const,nsmul_eq_mul,power,rpow_neg r.hp.le] at h₂
  have hp : 0 < power d β := rpow_pos_of_pos r.hp _
  have he : (H.card:ℝ)/(power d β) ≤ 5*N n d*L d := by
    unfold power
    rw [div_eq_mul_inv]
    change (∑ i ∈ H, p i) ≤ 0.986*L d*N n d at h₁
    linarith only [h₁,h₂,mul_nonneg hN.le (by linarith [r.hL] : 0 ≤ L d)]
  exact (div_le_iff₀ hp).mp he

theorem no_excess (e : Equations G l p) (H : Finset (Fin n)) :
    graphExcess G H (high (· ∈ H) p) 1 = 0 := by
  have hw := high_range (· ∈ H) e.range
  unfold graphExcess
  rw [card_eq_zero]
  apply filter_false_of_mem
  intro i _
  apply not_lt.mpr
  apply prod_le_one
  · exact fun j _ => sub_nonneg.mpr ((hw j).2.trans (by norm_num))
  · exact fun j _ => sub_le_self _ (hw j).1

theorem early_agreement (w : Wide d β) (hn : 0 < n) (e : Equations G l p)
    (hc : CriticalCut 1000 (tiny d β) d G) (hv : Claim d β n G)
    (hin : ∀ i ∈ H, power d (-β)/2 ≤ p i) (ha : ∀ i ∉ H, p i ≤ power d (-β))
    (hb : B d H p ≤ 0.986*L d) :
    Agreement d β G H l p 1 ∧
      power d 0.01 ≤ scaled ((d:ℝ)/n) (exteriorVacancy G H p 1) := by
  have r := w.toReady
  have hL : 0 < L d := by linarith [r.hL]
  have hs := early_size r hn hin hb
  have hcap := hs.trans (cap_first r n)
  haveI : Nonempty (Outside H) := (outside_half hn
    (by linarith [(r.cap_bound r.pos.le le_rfl).2.1,r.negligible]) H hcap).1
  have h₀ := (hv H _ (high_range (· ∈ H) e.range) (fun i hi => if_neg hi)).1 hs
    (hb.trans (by linarith))
  have h₁ : power d 0.01 ≤ scaled ((d:ℝ)/n) (exteriorVacancy G H p 1) := by
    rw [vacancy_mass,show power d 0.01 = d*power d (-0.99) by
      unfold power
      conv_rhs => lhs; rw [← rpow_one (d:ℝ)]
      rw [← rpow_add r.hp]; norm_num]
    refine (mul_le_mul_of_nonneg_left h₀.1 (Nat.cast_nonneg (α:=ℝ) d)).trans_eq ?_
    ring
  have h₂ : trunc d β ≤ 1 := rpow_le_one_of_one_le_of_nonpos r.one (by linarith [r.pos])
  have W : Window d β G H l p 1 :=
    ⟨r,hn,e,hc,ha,low_mass_uniform r e hn hc ha,h₂,by
      rw [no_excess e,Nat.cast_zero,N]; positivity⟩
  exact ⟨agreement w W (w.early_test.trans
    (mul_le_mul_of_nonneg_left h₁ (rpow_nonneg r.hp.le _))),h₁⟩
end
end Transition.Field
#print axioms Transition.Field.early_agreement



