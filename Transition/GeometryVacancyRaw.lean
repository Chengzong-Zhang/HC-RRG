import Transition.GeometryVacancyTransfer

namespace Transition.Vacancy
noncomputable section
open P8Hardcore Real Finset Classical Filter
variable {n d : ℕ} {G : Graph n} {H Y : Finset (Fin n)} {w : Fin n → ℝ} {M : ℝ}

def raw (G : Graph n) (H : Finset (Fin n)) (w : Fin n → ℝ) (j : Fin n) :=
  if j ∉ H then (∏ i ∈ univ.filter (G.Adj j), (1-w i)) else 0

theorem outside_sum (H : Finset (Fin n)) (u : Fin n → ℝ) :
    (∑ i, if i ∉ H then u i else 0) = ∑ j : Outside H, u j.val := by
  rw [← sum_filter]
  exact sum_subtype _ (fun _ => by simp) _

theorem raw_total (G : Graph n) (H : Finset (Fin n)) (w : Fin n → ℝ)
    (hw : ∀ i, 0 ≤ w i ∧ w i ≤ 0.514) :
    (∑ i, raw G H w i) = total G H w 1 := by
  have h (i : Fin n) : vertexVacancy G w i ≤ 1 := by
    apply prod_le_one
    · exact fun j _ => sub_nonneg.mpr ((hw j).2.trans (by norm_num))
    · exact fun j _ => sub_le_self _ (hw j).1
  unfold raw total
  rw [outside_sum]
  exact sum_congr rfl (fun i _ => (min_eq_left (h i.val)).symm)

theorem raw_tested (G : Graph n) (H Y : Finset (Fin n)) (w : Fin n → ℝ)
    (hw : ∀ i, 0 ≤ w i ∧ w i ≤ 0.514) :
    (∑ i, if 0 < degreeInto G Y i then raw G H w i else 0) = tested G H Y w 1 := by
  have h (i : Fin n) : vertexVacancy G w i ≤ 1 := by
    apply prod_le_one
    · exact fun j _ => sub_nonneg.mpr ((hw j).2.trans (by norm_num))
    · exact fun j _ => sub_le_self _ (hw j).1
  unfold tested
  simp only [min_eq_left (h _)]
  rw [← outside_sum H (fun i => if 0 < degreeInto G Y i then vertexVacancy G w i else 0)]
  apply sum_congr rfl
  intro i _
  unfold raw
  split_ifs <;> rfl

theorem raw_trimmed (G : Graph n) (H : Finset (Fin n)) (w : Fin n → ℝ) (hM : 0 ≤ M) :
    (∑ i, min (raw G H w i) M) = total G H w M := by
  unfold total
  rw [← outside_sum H (fun i => min (vertexVacancy G w i) M)]
  apply sum_congr rfl
  intro i _
  unfold raw
  split
  · rfl
  · exact min_eq_left hM

theorem raw_trimmed_tested (G : Graph n) (H Y : Finset (Fin n)) (w : Fin n → ℝ) (hM : 0 ≤ M) :
    (∑ i, if 0 < degreeInto G Y i then min (raw G H w i) M else 0) = tested G H Y w M := by
  unfold tested
  rw [← outside_sum H (fun i => if 0 < degreeInto G Y i then min (vertexVacancy G w i) M else 0)]
  apply sum_congr rfl
  intro i _
  unfold raw
  split_ifs <;> first | rfl | exact min_eq_left hM

theorem raw_excess (G : Graph n) (H : Finset (Fin n)) (w : Fin n → ℝ) (hM : 0 ≤ M) :
    ((univ.filter (fun i => M < raw G H w i)).card:ℝ) = graphExcess G H w M := by
  unfold graphExcess
  rw [← sum_boole,← sum_boole,
    ← outside_sum H (fun i => if M < vertexVacancy G w i then 1 else 0)]
  apply sum_congr rfl
  intro i _
  by_cases hi : i ∈ H
  · simp [raw,hi,not_lt.mpr hM]
  · simp [raw,hi,vertexVacancy]

theorem outside_degree (hG : ∀ i, (G.neighborSet i).ncard = d) (H : Finset (Fin n))
    (i : Fin n) :
    ((univ.filter (fun j => G.Adj i j ∧ j ∉ H)).card:ℝ) = (d:ℝ)-degreeInto G H i := by
  have hh : (↑(univ.filter (G.Adj i)) : Set (Fin n)) = G.neighborSet i := by
    ext j
    simp
  have hd := hG i
  rw [← hh,Set.ncard_coe_Finset] at hd
  have hc := filter_card_add_filter_neg_card_eq_card (s:=univ.filter (G.Adj i)) (fun j => j ∈ H)
  have he : (univ.filter (G.Adj i)).filter (· ∈ H) = H.filter (G.Adj i) := by
    ext j
    simp [and_comm]
  rw [he,filter_filter,hd] at hc
  rw [eq_sub_iff_add_eq]
  exact_mod_cast (add_comm _ _).trans hc
end
end Transition.Vacancy
#print axioms Transition.Vacancy.raw_excess
#print axioms Transition.Vacancy.outside_degree

