import Transition.GeometryVacancyFieldGood

namespace Transition.Field
noncomputable section
open Classical Finset P8Hardcore Real Vacancy

private theorem good_slack_budget {d : ℕ} {β m v : ℝ}
    (w : Wide d β) (hm : m ≤ 3*L d) (hv : 0.486 ≤ v) :
    y d β*v*(m-√(y d β)/2) <
      y d β*(v-23*y d β)*m-2*power d (-β/5) := by
  have r := w.toReady
  have hy : 0 < y d β := rpow_pos_of_pos r.hp _
  have ht : √(y d β) = power d (-(β/100)/2) := by
    rw [sqrt_eq_rpow,y,power,power,← Real.rpow_mul r.hp.le]
    congr 1
    ring
  have h₁ : 100000*L d^2*y d β ≤ √(y d β) := by
    rw [ht]
    exact w.budget (by linarith [r.pos])
  have h₂ : 100000*L d^2*power d (-β/5) ≤ y d β*√(y d β) := by
    rw [ht,y,power,power,power,← Real.rpow_add r.hp]
    exact w.budget (by linarith [r.pos])
  have h₃ : L d ≤ L d^2 := by nlinarith [r.hL]
  have h₄ : 1 ≤ L d^2 := one_le_pow₀ r.hL
  have h₅ : 0 ≤ power d (-β/5) := rpow_nonneg r.hp.le _
  have hs : 0 < √(y d β) := by positivity
  linarith only [h₂,mul_le_mul_of_nonneg_right h₁ hy.le,mul_le_mul_of_nonneg_right h₄ h₅,
    mul_le_mul_of_nonneg_right h₃ (sq_nonneg (y d β)),mul_le_mul_of_nonneg_right hm
      (sq_nonneg (y d β)),mul_le_mul_of_nonneg_right hv (mul_pos hy hs).le,mul_pos hy hs]

/-- A finite graph estimate with slack in the score error and the
violation threshold, for passing the strict violation event to a limit. -/
theorem good_with_test_slack {d n : ℕ} {β : ℝ} {G : Graph n}
    {H : Finset (Fin n)} {p : Fin n → ℝ} (w : Wide d β) (hn : 0 < n)
    (hcut : CriticalCut 1000 (1/2) d G) (hv : Claim d β n G)
    (hp : ∀ i, 0 < p i ∧ p i ≤ 0.514) (hs : (H.card:ℝ) ≤ 10*N n d*L d)
    (hb : 0.984*L d ≤ B d H p) (hu : B d H p ≤ (1+β/4)*L d)
    (hm : M d H p ≤ 3*L d)
    (he : scaled ((d:ℝ)/n) (fun i =>
      |comparison (exteriorVacancy G H p (trunc d β)) (exteriorWeight H p) i -
        exteriorWeight H p i|) ≤ 2*power d (-β/5)) :
    ((H.filter fun i => row G (low (· ∈ H) p) i <
      (1-p i)*(M d H p-√(y d β)/2)).card:ℝ) ≤ 2*(y d β*N n d) := by
  let S := H.filter fun i => row G (low (· ∈ H) p) i <
    (1-p i)*(M d H p-√(y d β)/2)
  change (S.card:ℝ) ≤ _
  have r := w.toReady
  have hcap : (H.card:ℝ) ≤ cap d 0*n := by rwa [r.cap_normal]
  haveI : Nonempty (Outside H) := (outside_half hn
    (by linarith [(r.cap_bound le_rfl r.pos.le).2.1,r.negligible]) H hcap).1
  by_contra! h
  have hSH : S ⊆ H := filter_subset _ _
  obtain ⟨Y,hY,hy,hdeg⟩ := middle_selection w hn hcut hs hSH h
  have hYH := hY.trans hSH
  have hw := high_range (· ∈ H) hp
  have hvac := (hv H _ hw (fun i hi => if_neg hi)).2.1 hs hb hu
  have hh := (le_div_iff₀ hvac.2.1).mp (hvac.2.2.2 Y ⟨hYH,hy,hdeg⟩)
  have hR (i : Outside H) : 0 < exteriorVacancy G H p (trunc d β) i := by
    simp only [exteriorVacancy,raw,if_pos i.property,vertexVacancy]
    exact lt_min (prod_pos fun j _ => by linarith [(hw j).2]) (rpow_pos_of_pos r.hp _)
  have hl := actual_hit r.hd hn (fun i => (hp i).1) hR hh he
  have hnon (i : Fin n) : 0 ≤ row G (low (· ∈ H) p) i := by
    exact sum_nonneg fun j _ => by
      unfold low
      split
      · exact le_rfl
      · exact (hp j).1.le
  have ha : 0 ≤ M d H p-√(y d β)/2 := by
    have hy₀ : 0 ≤ y d β := rpow_nonneg r.hp.le _
    have hN : 0 ≤ N n d := by unfold N; positivity
    obtain ⟨i,hi⟩ := card_pos.mp (Nat.cast_pos (α:=ℝ) |>.mp
      ((mul_nonneg (by norm_num : (0:ℝ) ≤ 2) (mul_nonneg hy₀ hN)).trans_lt h))
    exact (pos_of_mul_pos_right ((hnon i).trans_lt (mem_filter.mp hi).2)
      (by linarith [(hp i).2] : 0 ≤ 1-p i)).le
  have hu' : ∀ i ∈ Y, row G (low (· ∈ H) p) i ≤
      (1-high (· ∈ H) p i)*(M d H p-√(y d β)/2) := by
    intro i hi
    rw [high,if_pos (hYH hi)]
    exact (mem_filter.mp (hY hi)).2.le
  exact not_le.mpr (good_slack_budget w hm (wmean_range Y hw).1)
    (hl.trans (violations_upper r hn hy ha hw hu'))

end
end Transition.Field

#print axioms Transition.Field.good_with_test_slack
