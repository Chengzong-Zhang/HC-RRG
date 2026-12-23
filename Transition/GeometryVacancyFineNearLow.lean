import Transition.GeometryVacancyFineNearBand
namespace Transition.Field.Fine.Refined
noncomputable section
open Real P8Hardcore Finset Classical Filter Vacancy
variable {n d : ℕ} {G : Graph n} {S T : Finset (Fin n)}
variable {l s θ : ℝ} {p : Fin n → ℝ} {H : Finset (Fin n)}
variable {a b t u v D : ℝ}


theorem refined_cost (r : Degree d)
    (hs : 0 < s) (hs' : s ≤ power d (-0.245)) (hs₁ : s < 1) (hl : 0 < l) (hl' : l ≤ 1.05) :
    s*z l s ≤ 2*power d (-0.245)*L d := by
  let D := power d (-0.245)
  have hD : 0 < D := rpow_pos_of_pos r.hp _
  have he : log D = -0.245*L d := by rw [show D = (d:ℝ)^(-0.245:ℝ) from rfl,log_rpow r.hp,L]
  have h₁ := log_le_sub_one_of_pos (div_pos hD hs)
  rw [log_div hD.ne' hs.ne',he] at h₁
  have h₂ := mul_le_mul_of_nonneg_left h₁ hs.le
  rw [mul_sub,mul_sub,mul_div_cancel₀ _ hs.ne'] at h₂
  have hp : 0 < 1-s := by linarith
  have h₃ := log_le_sub_one_of_pos (mul_pos hl hp)
  have h₄ : log (l*(1-s)) ≤ 0.05 := by
    linarith only [h₃,hl',mul_le_of_le_one_right hl.le (sub_le_self 1 hs.le)]
  unfold z
  rw [log_div (mul_pos hl hp).ne' hs.ne']
  have hL := r.hl
  have h₅ : 0.245*L d ≤ L d := mul_le_of_le_one_left (by linarith) (by norm_num)
  change s ≤ D at hs'
  change _ ≤ 2*D*L d
  linarith only [h₂,mul_le_mul_of_nonneg_left h₄ hs.le,mul_le_mul_of_nonneg_left h₅ hs.le,
    mul_le_mul_of_nonneg_right hs' (by linarith : 0 ≤ L d),
    mul_le_mul_of_nonneg_left hL hD.le,hs]

theorem refined_low {I : Type} (r : Degree d) (T : Finset I) {p : I → ℝ} {A : I → Prop}
    (hp : ∀ i, 0 < p i ∧ p i ≤ 0.514) (ha : ∀ i, ¬A i → p i ≤ power d (-0.245))
    (hs : 0 < s) (hs' : s ≤ power d (-0.245)) (hl : 0 < l) (hl' : l ≤ 1.05) :
    let Z := ∑ j ∈ T, phi s (p j)
    let U := ∏ j ∈ T, (1-high A p j)
    let M := ∑ j ∈ T, low A p j
    let e := z l s-Z
    let ξ := log (l*U/s)-M
    0 < U ∧ e ≤ ξ ∧ ξ ≤ 8*power d (-0.245)*(L d+M)+2*|e| := by
  intro Z U M e ξ
  have hD : power d (-0.245) ≤ 0.001 :=
    (width r (by norm_num : (0.0001:ℝ) ≤ 0.245)).trans (by norm_num)
  have hd : 0 < power d (-0.245) := rpow_pos_of_pos r.hp _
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
  have h₂ := refined_cost r hs hs' hsl hl hl'
  change 0 ≤ Z+log U-M at ha₀
  change Z+log U-M ≤ 3*s*Z+2*power d (-0.245)*M at ha₁
  have he : 3*s*Z ≤ 3*s*z l s+|e| := by
    have h₃ := mul_le_mul_of_nonneg_left (neg_le_abs e) hs.le
    have h₄ := mul_le_mul_of_nonneg_right (show 3*s ≤ 1 by linarith) (abs_nonneg e)
    unfold e at *
    linarith only [h₃,h₄]
  refine ⟨hu,?_,?_⟩
  · unfold e
    linarith only [ha₀,h₀,hx]
  · have hh : z l s-Z ≤ |e| := le_abs_self e
    have hl' : power d (-0.245) ≤ power d (-0.245)*L d := le_mul_of_one_le_right hd.le r.hl
    have h₅ : ξ ≤ 2*|e|+2*power d (-0.245)+3*(s*z l s)+2*power d (-0.245)*M := by
      calc
        ξ = (z l s-Z)+(Z+log U-M)+ -log (1-s) := by rw [hx]; ring
        _ ≤ |e| + ((3*s*z l s+|e|)+2*power d (-0.245)*M) + 2*power d (-0.245) :=
          add_le_add (add_le_add hh (ha₁.trans (add_le_add he le_rfl))) h₁
        _ = _ := by ring
    linarith only [h₅,h₂,hl',mul_nonneg hd.le hM]

theorem low_equation (e : Supersolution G l p) (r : Degree d) (hH : ∀ i ∉ H, p i ≤ power d (-0.245)) (i : Fin n)
    (hi : i ∉ H) :
    let R := raw G H (high (· ∈ H) p) i
    let M := row G (low (· ∈ H) p) i
    0 < R ∧ 0 ≤ log (l*R/p i)-M ∧
      log (l*R/p i)-M ≤ 8*power d (-0.245)*(L d+M)+2*mismatch G l p i := by
  have h := refined_low r (neighbors G i) e.range (A:=(· ∈ H)) hH (e.sites i).1
    (hH i hi) e.activity e.bounded
  simp only [raw,if_pos hi]
  exact ⟨h.1,(sub_nonneg.mpr (e.dominates i)).trans h.2.1,h.2.2⟩

end
end Transition.Field.Fine.Refined
#print axioms Transition.Field.Fine.Refined.low_equation


