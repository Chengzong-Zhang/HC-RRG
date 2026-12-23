import Transition.GeometryVacancyScale
import Transition.GeometryVacancyPalette
import Transition.GeometryVacancyCount
import Transition.GeometryVacancyFirst

namespace Transition.Vacancy
noncomputable section
open P8Hardcore Real Finset Classical Filter
variable {n d : ℕ} {c : ℝ}

theorem outside_half (hn : 0 < n) (hc : c ≤ 1/2)
    (H : Finset (Fin n)) (hH : (H.card:ℝ) ≤ c*n) :
    Nonempty (Outside H) ∧ (n:ℝ)/2 ≤ Fintype.card (Outside H) ∧
      (Fintype.card (Outside H):ℝ) ≤ n := by
  have hp : (0:ℝ) < n := by positivity
  have he : Fintype.card (Outside H) = n-H.card := by
    unfold Outside
    rw [Fintype.card_subtype_compl (· ∈ H),Fintype.card_coe,Fintype.card_fin]
  have hh := hH.trans (mul_le_mul_of_nonneg_right hc hp.le)
  have hi : H.card < n := Nat.cast_lt (α:=ℝ) |>.mp (by linarith)
  rw [← Fintype.card_pos_iff,he,Nat.cast_sub hi.le]
  exact ⟨Nat.sub_pos_of_lt hi,by linarith,sub_le_self _ (Nat.cast_nonneg _)⟩

theorem slot_risk {H : Finset (Fin n)} (hh : (Fintype.card (Outside H):ℝ) ≤ n)
    (d k : ℕ) {a b : ℝ} (hab : a ≤ b) :
    ((Fintype.card (Outside H × Fin d):ℝ)+1)^k * (2*exp a) ≤
      ((n:ℝ)*d+1)^k * (2*exp b) := by
  rw [Fintype.card_prod,Fintype.card_fin,Nat.cast_mul]
  exact mul_le_mul (pow_le_pow_left₀ (by positivity)
    (add_le_add (mul_le_mul_of_nonneg_right hh (Nat.cast_nonneg _)) le_rfl) k)
    (mul_le_mul_of_nonneg_left (exp_le_exp.mpr hab) (by norm_num)) (by positivity) (by positivity)

theorem relative_whp (hd : 2 ≤ d) (hc₀ : 0 ≤ c) (hc₁ : c ≤ 1/2)
    (Y : Palette d → Prop) {b : ℝ} (hb : 0 < b) (hr : 6*L d*c+1/d < b/880) :
    WithHighProbabilityDegree d (fun n => gridControl c none
      (fun H f => relativeControl d H f none (paintWeight d) Y b)) := by
  have hd' : 0 < d := by omega
  letI : NeZero d := ⟨hd'.ne'⟩
  apply whp_support hd' (paint_card hd) hc₀ (by linarith) hr
  intro n hn H hH f hf
  obtain ⟨h₀,h₁,h₂⟩ := outside_half hn hc₁ H hH
  refine (graph_relative_control H f none hf (paintWeight d) Y paint_range hb).trans
    (slot_risk h₂ _ _ ?_)
  linarith only [mul_le_mul_of_nonneg_right h₁ hb.le]

theorem product_whp (hd : 2 ≤ d) (hc₀ : 0 ≤ c) (hc₁ : c ≤ 1/2)
    (Y : Palette d → Prop) {M δ v : ℝ} (hM : 0 < M) (hv : 0 ≤ v) (hδ : 0 < δ)
    (hr : 6*L d*c+1/d < δ^2/(8*(v+M*δ))) :
    WithHighProbabilityDegree d (fun n => gridControl c none
      (fun H f => productControl d H f none (paintWeight d) Y M δ v)) := by
  have hd' : 0 < d := by omega
  letI : NeZero d := ⟨hd'.ne'⟩
  apply whp_support hd' (paint_card hd) hc₀ (by linarith) hr
  intro n hn H hH f hf
  obtain ⟨h₀,h₁,h₂⟩ := outside_half hn hc₁ H hH
  refine (graph_product_control H f none hf (paintWeight d) Y paint_range hM hv hδ).trans
    (slot_risk h₂ _ _ ?_)
  rw [show -(δ^2/(8*(v+M*δ)))*n = -(n/2:ℝ)*δ^2/(4*(v+M*δ)) by field_simp; ring]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (neg_le_neg h₁)
    (sq_nonneg _)) (by positivity)

theorem count_whp (hd : 2 ≤ d) (hc₀ : 0 ≤ c) (hc₁ : c ≤ 1/2)
    {M t q k : ℝ} (hM : 0 < M) (ht : 0 ≤ t) (hq : 0 ≤ q)
    (hr : 6*L d*c+1/d < t*k-q*exp t) :
    WithHighProbabilityDegree d (fun n => gridControl c none
      (fun H f => countControl d H f none (paintWeight d) M q (k*n))) := by
  have hd' : 0 < d := by omega
  letI : NeZero d := ⟨hd'.ne'⟩
  apply whp_support hd' (paint_card hd) hc₀ (by linarith) hr
  intro n hn H hH f hf
  obtain ⟨h₀,h₁,h₂⟩ := outside_half hn hc₁ H hH
  refine (graph_count_control H f none hf (paintWeight d) paint_range hM ht q (k*n)).trans ?_
  refine le_trans ?_ (slot_risk h₂ d _ (a:=Fintype.card (Outside H)*q*exp t-t*(k*n)) ?_)
  · exact mul_le_mul_of_nonneg_left (by linarith only [exp_pos (Fintype.card (Outside H)*q*exp t-t*(k*n))]) (by positivity)
  · linarith only [mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h₂ hq) (exp_nonneg t)]

end
end Transition.Vacancy
#print axioms Transition.Vacancy.relative_whp
#print axioms Transition.Vacancy.product_whp
#print axioms Transition.Vacancy.count_whp

