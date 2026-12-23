import Transition.GeometryVacancyFieldPhi

namespace Transition.Field
noncomputable section
open P8Hardcore Real Finset Classical Filter
variable {s l D : ℝ} {d : ℕ} {β : ℝ} {I : Type}

def high (A : I → Prop) (p : I → ℝ) (j : I) := if A j then p j else 0
def low (A : I → Prop) (p : I → ℝ) (j : I) := if A j then 0 else p j

theorem high_range (A : I → Prop) {p : I → ℝ} (hp : ∀ i, 0 < p i ∧ p i ≤ 0.514) (i : I) :
    0 ≤ high A p i ∧ high A p i ≤ 0.514 := by
  unfold high
  split
  · exact ⟨(hp i).1.le,(hp i).2⟩
  · norm_num

theorem low_range {A : I → Prop} {p : I → ℝ} (hp : ∀ i, 0 < p i ∧ p i ≤ 0.514)
    (ha : ∀ i, ¬A i → p i ≤ D) (hD : 0 ≤ D) (i : I) :
    0 ≤ low A p i ∧ low A p i ≤ D := by
  unfold low
  split
  · exact ⟨le_rfl,hD⟩
  · exact ⟨(hp i).1.le,ha _ ‹_›⟩

theorem branch_bound (T : Finset I) {p : I → ℝ} (hp : ∀ i, 0 < p i ∧ p i ≤ 0.514)
    (hs : 0 < s) (he : ∀ j ∈ T, s+p j < 1) :
    (∑ j ∈ T, p j) ≤ ∑ j ∈ T, phi s (p j) :=
  sum_le_sum (fun j hj => phi_lower hs.le (hp j).1.le (he j hj))

theorem branch_linear (T : Finset I) {p : I → ℝ} {A : I → Prop}
    (hp : ∀ i, 0 < p i ∧ p i ≤ 0.514) (ha : ∀ i, ¬A i → p i ≤ D)
    (hs : 0 < s) (hs' : s ≤ D) (hD : D ≤ 0.001) :
    let Z := ∑ j ∈ T, phi s (p j)
    let U := ∏ j ∈ T, (1-high A p j)
    let M := ∑ j ∈ T, low A p j
    0 < U ∧ 0 ≤ Z+log U-M ∧ Z+log U-M ≤ 3*s*Z+2*D*M := by
  intro Z U M
  have h (j : I) : 0 < 1-high A p j := by linarith [(high_range A hp j).2]
  have hz := branch_bound T hp hs (fun j _ => by linarith [(hp j).2])
  have hk (j : I) := phi_split hs.le hs' hD (hp j).1.le (hp j).2 (A j) (ha j)
  refine ⟨prod_pos (fun j _ => h j),?_⟩
  unfold Z U M
  rw [log_prod T _ (fun j _ => (h j).ne'),← sum_add_distrib,← sum_sub_distrib]
  refine ⟨sum_nonneg (fun j _ => (hk j).1),?_⟩
  refine le_trans (sum_le_sum (fun j _ => (hk j).2)) ?_
  simp only [sum_add_distrib,← mul_sum]
  exact add_le_add (mul_le_mul_of_nonneg_left hz (by positivity)) le_rfl

/-- Local form of cr:low, valid also on any infinite graph whose specified
neighborhood is finite. The error includes an explicit branch-equation defect. -/
theorem local_low (r : Vacancy.Ready d β) (T : Finset I) {p : I → ℝ} {A : I → Prop}
    (hp : ∀ i, 0 < p i ∧ p i ≤ 0.514) (ha : ∀ i, ¬A i → p i ≤ power d (-β))
    (hs : 0 < s) (hs' : s ≤ power d (-β)) (hl : 0 < l) (hl' : l ≤ 1.05) :
    let Z := ∑ j ∈ T, phi s (p j)
    let U := ∏ j ∈ T, (1-high A p j)
    let M := ∑ j ∈ T, low A p j
    let e := z l s-Z
    let ξ := log (l*U/s)-M
    0 < U ∧ e ≤ ξ ∧ ξ ≤ 8*power d (-β)*(L d+M)+2*|e| := by
  intro Z U M e ξ
  have hD : power d (-β) ≤ 0.001 := by
    refine le_trans ?_ (r.negligible.trans (by norm_num))
    exact rpow_le_rpow_of_exponent_le r.one (by linarith [r.pos])
  have hd : 0 < power d (-β) := rpow_pos_of_pos r.hp _
  have hsl : s < 1 := by linarith
  obtain ⟨hu,ha₀,ha₁⟩ := branch_linear T hp ha hs hs' hD
  have hx : ξ = z l s + log U - M - log (1-s) := by
    have ht := sub_pos.mpr hsl
    unfold ξ z
    rw [log_div (mul_pos hl hu).ne' hs.ne',log_mul hl.ne' hu.ne',
      log_div (mul_pos hl ht).ne' hs.ne',log_mul hl.ne' ht.ne']
    ring
  have hM : 0 ≤ M := sum_nonneg fun i _ => (low_range hp ha hd.le i).1
  obtain ⟨h₀,h₁⟩ := self_log_cost hs hs' hD
  have h₂ := self_field_cost r hs hs' hsl hl hl'
  change 0 ≤ Z+log U-M at ha₀
  change Z+log U-M ≤ 3*s*Z+2*power d (-β)*M at ha₁
  have he : 3*s*Z ≤ 3*s*z l s+|e| := by
    have h₃ := mul_le_mul_of_nonneg_left (neg_le_abs e) hs.le
    have h₄ := mul_le_mul_of_nonneg_right (show 3*s ≤ 1 by linarith) (abs_nonneg e)
    unfold e at *
    linarith only [h₃,h₄]
  refine ⟨hu,?_,?_⟩
  · unfold e
    linarith only [ha₀,h₀,hx]
  · have hh : z l s-Z ≤ |e| := le_abs_self e
    linarith only [hh,hx,ha₁,h₁,h₂,he,mul_le_mul_of_nonneg_left r.hL hd.le,
      mul_nonneg hd.le hM]
end
end Transition.Field
#print axioms Transition.Field.local_low
