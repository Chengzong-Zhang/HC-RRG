import Transition.GeometryVacancyRange
import Transition.GeometryVacancyAll

namespace Transition.Vacancy
noncomputable section
open P8Hardcore Real Finset Classical
variable {n d : ℕ} {G : Graph n} {H Y : Finset (Fin n)} {w : Fin n → ℝ} {M : ℝ}

def total (G : Graph n) (H : Finset (Fin n)) (w : Fin n → ℝ) (M : ℝ) :=
  ∑ j : Outside H, min (vertexVacancy G w j.val) M

def tested (G : Graph n) (H Y : Finset (Fin n)) (w : Fin n → ℝ) (M : ℝ) :=
  ∑ j : Outside H, if 0 < degreeInto G Y j.val then min (vertexVacancy G w j.val) M else 0

theorem total_eq (hd : 0 < d) (hG : ∀ i, (G.neighborSet i).ncard = d)
    (hw : ∀ i, 0 ≤ w i ∧ w i ≤ 0.514) (hs : ∀ i ∉ H, w i = 0) (Y : Finset (Fin n)) :
    observedProduct G H (paint d H Y w) (paintWeight d) (fun _ => True) M =
      total G H (rounded d ∘ w) M := by
  unfold observedProduct total
  rw [paint_weight hd H Y w hw hs]
  refine sum_congr rfl (fun j _ => if_pos ?_)
  have hc : (univ.filter (G.Adj j.val)).card = d := by
    have hh : (↑(univ.filter (G.Adj j.val)) : Set (Fin n)) = G.neighborSet j.val := by
      ext i
      simp
    rw [← Set.ncard_coe_Finset,hh,hG]
  obtain ⟨i,hi⟩ := card_pos.mp (hc.symm ▸ hd : 0 < (univ.filter (G.Adj j.val)).card)
  exact ⟨i,(mem_filter.mp hi).2,trivial⟩

theorem tested_eq (hd : 0 < d) (hy : Y ⊆ H)
    (hw : ∀ i, 0 ≤ w i ∧ w i ≤ 0.514) (hs : ∀ i ∉ H, w i = 0) :
    observedProduct G H (paint d H Y w) (paintWeight d) (paintHit d) M =
      tested G H Y (rounded d ∘ w) M := by
  unfold observedProduct tested
  rw [paint_weight hd H Y w hw hs]
  simp only [paint_hit hy,degreeInto,card_pos,Finset.Nonempty,mem_filter]
  apply sum_congr rfl
  intro j _
  by_cases h : ∃ i ∈ Y, G.Adj j.val i
  · obtain ⟨i,hi,hij⟩ := h
    rw [if_pos (show ∃ i, G.Adj j.val i ∧ i ∈ Y from ⟨i,hij,hi⟩),
      if_pos (show ∃ i ∈ Y, G.Adj j.val i from ⟨i,hi,hij⟩)]
  · have h' : ¬ ∃ i, G.Adj j.val i ∧ i ∈ Y := by
      rintro ⟨i,hij,hi⟩
      exact h ⟨i,hi,hij⟩
    rw [if_neg h',if_neg h]

theorem total_reference (hd : 0 < d) (Y : Finset (Fin n))
    (hw : ∀ i, 0 ≤ w i ∧ w i ≤ 0.514) (hs : ∀ i ∉ H, w i = 0) :
    reference G d H (paint d H Y w) none (paintWeight d) (fun _ => True) =
      (1-slotMass G d H w)^d := by
  simp only [reference,if_true,moment_factor hd H Y w hw hs,hitMean,sub_self,
    zero_pow hd.ne',sub_zero]

theorem tested_reference (hd : 0 < d) (hy : Y ⊆ H)
    (hw : ∀ i, 0 ≤ w i ∧ w i ≤ 0.514) (hs : ∀ i ∉ H, w i = 0) :
    reference G d H (paint d H Y w) none (paintWeight d) (paintHit d) =
      hitMean d (1-slotMass G d H w) (slotHits G d H Y w) := by
  rw [reference,moment_factor hd H Y w hw hs,moment_hits hd hy w hw hs]

theorem monotone_products (hd : 0 < d) (hG : ∀ i, (G.neighborSet i).ncard = d)
    (hw : ∀ i, 0 ≤ w i ∧ w i ≤ 0.514) (hM : 0 ≤ M) (i : Fin n) :
    vertexVacancy G w i ≤ vertexVacancy G (rounded d ∘ w) i ∧
    min (vertexVacancy G w i) M ≤ min (vertexVacancy G (rounded d ∘ w) i) M ∧
    min (vertexVacancy G (rounded d ∘ w) i) M ≤
      min (vertexVacancy G w i) M * exp (3/(d:ℝ)^2) := by
  have h := rounded_products (univ.filter (G.Adj i)) w hd (degree_le hG univ i)
    (fun i _ => hw i)
  refine ⟨h.1,min_le_min h.1 le_rfl,?_⟩
  rw [min_mul_of_nonneg _ _ (exp_nonneg _)]
  exact le_min ((min_le_left _ _).trans h.2)
    ((min_le_right _ _).trans (le_mul_of_one_le_right hM (one_le_exp_iff.mpr (by positivity))))

theorem monotone_sums (hd : 0 < d) (hG : ∀ i, (G.neighborSet i).ncard = d)
    (hw : ∀ i, 0 ≤ w i ∧ w i ≤ 0.514) (hM : 0 ≤ M) (H Y : Finset (Fin n)) :
    total G H w M ≤ total G H (rounded d ∘ w) M ∧
    total G H (rounded d ∘ w) M ≤ total G H w M * exp (3/(d:ℝ)^2) ∧
    tested G H Y (rounded d ∘ w) M ≤ tested G H Y w M * exp (3/(d:ℝ)^2) ∧
    graphExcess G H w M ≤ graphExcess G H (rounded d ∘ w) M := by
  have h := monotone_products hd hG hw hM
  simp only [total,tested,sum_mul,graphExcess]
  refine ⟨sum_le_sum (fun i _ => (h i.val).2.1),sum_le_sum (fun i _ => (h i.val).2.2),
    sum_le_sum ?_,card_le_card ?_⟩
  · intro i _
    split
    · exact (h i.val).2.2
    · simp
  · intro i hi
    exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hi).2.trans_le (h i.val).1⟩
end
end Transition.Vacancy
#print axioms Transition.Vacancy.monotone_sums


