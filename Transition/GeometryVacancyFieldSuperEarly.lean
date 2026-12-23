import Transition.GeometryVacancyFieldSuperTrial
import Transition.GeometryVacancyFieldSmall
import Transition.GeometryVacancyFieldGood
namespace Transition.Field
noncomputable section
open Real P8Hardcore Finset Classical Filter Vacancy
variable {C l β : ℝ} {n d : ℕ} {G : Graph n} {H : Finset (Fin n)} {p : Fin n → ℝ}

namespace Supersolution
variable {t : ℝ}

theorem no_excess (e : Supersolution G l p) (H : Finset (Fin n)) :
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

theorem early_agreement (w : Wide d β) (hm : (d:ℝ)/n*totalMismatch G l p ≤ 1) (hn : 0 < n) (e : Supersolution G l p)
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
    ⟨r,hn,e,hm,hc,ha,approx_mass r e.toLocalData hn hm hc ha,h₂,by
      rw [no_excess e,Nat.cast_zero,N]; positivity⟩
  exact ⟨agreement w W (w.early_test.trans
    (mul_le_mul_of_nonneg_left h₁ (rpow_nonneg r.hp.le _))),h₁⟩
theorem early_row (r : Ready d β) (e : Supersolution G l p)
    {i : Fin n} (hi : power d (-β)/2 ≤ p i) :
    row G (low (· ∈ H) p) i ≤ β*L d+log 2.1 := by
  have h₀ : row G (low (· ∈ H) p) i ≤ row G p i := by
    refine sum_le_sum fun j _ => ?_
    unfold low
    split
    · exact (e.sites j).1.le
    · exact le_rfl
  have hp := (e.sites i).1
  have hq : 0 < 1-p i := by linarith [(e.range i).2]
  have hl := e.activity
  have hd : 0 < power d (-β) := rpow_pos_of_pos r.hp _
  have hu : l*(1-p i)/p i ≤ 2.1/power d (-β) := by
    rw [div_le_div_iff₀ hp hd]
    linarith only [hi,mul_le_mul_of_nonneg_right e.bounded hd.le,mul_pos (mul_pos hl hp) hd]
  refine (h₀.trans (e.row_le i)).trans ((log_le_log (by positivity : 0 < l*(1-p i)/p i) hu).trans_eq ?_)
  rw [log_div (by norm_num) hd.ne',power,log_rpow r.hp,L]
  ring

theorem small (w : Wide d β) (hm₀ : (d:ℝ)/n*totalMismatch G l p ≤ 1) (hn : 0 < n) (e : Supersolution G l p)
    (hc : CriticalCut 1000 (tiny d β) d G) (hcut : CriticalCut 1000 (1/2) d G)
    (hv : Claim d β n G) (hin : ∀ i ∈ H, power d (-β)/2 ≤ p i)
    (ha : ∀ i ∉ H, p i ≤ power d (-β)) (hb : B d H p ≤ 0.986*L d) :
    (H.card:ℝ) ≤ 2*(y d β*N n d) := by
  have r := w.toReady
  have hL : 0 < L d := by linarith [r.hL]
  have hs := early_size r hn hin hb
  have hcap := hs.trans (cap_first r n)
  haveI : Nonempty (Outside H) := (outside_half hn
    (by linarith [(r.cap_bound r.pos.le le_rfl).2.1,r.negligible]) H hcap).1
  by_contra! h
  obtain ⟨Y,hY,hy,hdeg⟩ := early_selection w hn hcut hs h
  have h₀ := (hv H _ (high_range (· ∈ H) e.range) (fun i hi => if_neg hi)).1 hs
    (hb.trans (by linarith))
  obtain ⟨he,hR⟩ := early_agreement w hm₀ hn e hc hv hin ha hb
  have ht : trunc d β ≤ 1 := rpow_le_one_of_one_le_of_nonpos r.one (by linarith [r.pos])
  have hl := actual_hit r.hd hn (fun i => (e.sites i).1) (vacancy_pos r e ha ht)
    (h₀.2 Y ⟨hY,hy,hdeg⟩) he.2.2.2
  have hm : 0.005*L d ≤ M d H p := by
    have hp : 0 < y d β := rpow_pos_of_pos r.hp _
    obtain ⟨i,hi⟩ := card_pos.mp (Nat.cast_pos (α:=ℝ) |>.mp ((by unfold N; positivity :
      (0:ℝ) ≤ 2*(y d β*N n d)).trans_lt h))
    have hh : p i ≤ l := (e.sites i).2.trans (div_le_self e.activity.le (by linarith [e.activity]))
    exact early_lower w he.1 (approx_mass r e.toLocalData hn hm₀ hc ha) ((hin i hi).trans hh) hR he.2.1
  have h₁ : 0 ≤ β*L d+log 2.1 := add_nonneg (mul_nonneg r.pos.le hL.le) (log_nonneg (by norm_num))
  have h₂ := violations_upper r hn hy h₁ (p:=fun _ => 0)
    (A:=row G (low (· ∈ H) p)) (by intro; norm_num)
    (fun i hi => by simpa using early_row (H:=H) r e (hin i (hY hi)))
  simp only [wMean,sum_const_zero,zero_div,sub_zero,mul_one] at h₂
  exact not_le.mpr (early_budget w hm) (hl.trans h₂)
theorem middle_agreement (w : Wide d β) (hm : (d:ℝ)/n*totalMismatch G l p ≤ 1) (hn : 0 < n) (e : Supersolution G l p)
    (hc : CriticalCut 1000 (tiny d β) d G) (hv : Claim d β n G)
    (ha : ∀ i ∉ H, p i ≤ power d (-β)) (hs : (H.card:ℝ) ≤ 10*N n d*L d)
    (hb : 0.985*L d ≤ B d H p) (hu : B d H p ≤ (1+β/5)*L d) :
    Agreement d β G H l p (trunc d β) ∧
    ∀ x, exterior d (log l) (B d H p) x → |M d H p-x| ≤ power d (-β/5) := by
  have r := w.toReady
  have hL : 0 < L d := by linarith [r.hL]
  have hcap : (H.card:ℝ) ≤ cap d 0*n := by rwa [r.cap_normal]
  haveI : Nonempty (Outside H) := (outside_half hn
    (by linarith [(r.cap_bound le_rfl r.pos.le).2.1,r.negligible]) H hcap).1
  have h₀ := (hv H _ (high_range (· ∈ H) e.range) (fun i hi => if_neg hi)).2.1 hs
    ((by linarith : 0.984*L d ≤ 0.985*L d).trans hb)
    (hu.trans (mul_le_mul_of_nonneg_right (by linarith [r.pos]) hL.le))
  have W : Window d β G H l p (trunc d β) :=
    ⟨r,hn,e,hm,hc,ha,approx_mass r e.toLocalData hn hm hc ha,le_rfl,h₀.2.2.1⟩
  have hr : |scaled ((d:ℝ)/n) (exteriorVacancy G H p (trunc d β))/(d*exp (-B d H p))-1| ≤
      7*power d (-β/3) := by rw [vacancy_mass]; exact h₀.1
  have h := w.middle_test.trans
    (mul_le_mul_of_nonneg_left (r0_lower w hu hr) (rpow_nonneg r.hp.le _))
  exact ⟨agreement w W h,fun _ hx => trial_distance w W hu hx hr⟩

theorem good (w : Wide d β) (hm₀ : (d:ℝ)/n*totalMismatch G l p ≤ 1) (hn : 0 < n) (e : Supersolution G l p)
    (hc : CriticalCut 1000 (tiny d β) d G) (hcut : CriticalCut 1000 (1/2) d G)
    (hv : Claim d β n G) (ha : ∀ i ∉ H, p i ≤ power d (-β))
    (hs : (H.card:ℝ) ≤ 10*N n d*L d) (hb : 0.985*L d ≤ B d H p)
    (hu : B d H p ≤ (1+β/5)*L d) :
    ((violations d β G H p).card:ℝ) ≤ 2*(y d β*N n d) := by
  have r := w.toReady
  have hL : 0 < L d := by linarith [r.hL]
  have hcap : (H.card:ℝ) ≤ cap d 0*n := by rwa [r.cap_normal]
  haveI : Nonempty (Outside H) := (outside_half hn
    (by linarith [(r.cap_bound le_rfl r.pos.le).2.1,r.negligible]) H hcap).1
  by_contra! h
  obtain ⟨Y,hY,hy,hdeg⟩ := middle_selection w hn hcut hs
    (show violations d β G H p ⊆ H from filter_subset _ _) h
  have h₁ : Y ⊆ H := hY.trans (filter_subset _ _)
  have hw := high_range (· ∈ H) e.range
  have h₀ := (hv H _ hw (fun i hi => if_neg hi)).2.1 hs
    ((by linarith : 0.984*L d ≤ 0.985*L d).trans hb)
    (hu.trans (mul_le_mul_of_nonneg_right (by linarith [r.pos]) hL.le))
  have hh := (le_div_iff₀ h₀.2.1).mp (h₀.2.2.2 Y ⟨h₁,hy,hdeg⟩)
  have he := (middle_agreement w hm₀ hn e hc hv ha hs hb hu).1.2.2.2
  have hl := actual_hit r.hd hn (fun i => (e.sites i).1) (vacancy_pos r e ha le_rfl) hh he
  have hm : 0 ≤ M d H p-√(y d β) := by
    have hp : 0 < y d β := rpow_pos_of_pos r.hp _
    have hN : 0 ≤ N n d := by unfold N; positivity
    obtain ⟨i,hi⟩ := card_pos.mp (Nat.cast_pos (α:=ℝ) |>.mp ((by positivity : (0:ℝ) ≤
      2*(y d β*N n d)).trans_lt h))
    have hn₀ : 0 ≤ row G (low (· ∈ H) p) i :=
      sum_nonneg fun j _ => (low_range e.range (A:=(· ∈ H)) ha (rpow_nonneg r.hp.le _) j).1
    exact (pos_of_mul_pos_right (hn₀.trans_lt (mem_filter.mp hi).2)
      (by linarith [(e.range i).2] : 0 ≤ 1-p i)).le
  have h₂ : ∀ i ∈ Y, row G (low (· ∈ H) p) i ≤ (1-high (· ∈ H) p i)*(M d H p-√(y d β)) := by
    intro i hi
    rw [high,if_pos (h₁ hi)]
    exact (mem_filter.mp (hY hi)).2.le
  exact not_le.mpr (good_budget w (approx_mass r e.toLocalData hn hm₀ hc ha) (wmean_range Y hw).1)
    (hl.trans (violations_upper r hn hy hm hw h₂))
end Supersolution
end
end Transition.Field
#print axioms Transition.Field.Supersolution.small
#print axioms Transition.Field.Supersolution.good
