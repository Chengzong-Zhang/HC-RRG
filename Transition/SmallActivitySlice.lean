import Transition.SmallActivitySquares
namespace Transition.Local
open P8Hardcore Finset
noncomputable section
open Classical
set_option maxHeartbeats 600000
variable {V : Type} [Fintype V] (G : SimpleGraph V) (u : V → ℝ) (v : V)

def baseSum (f : State G → ℝ) :=
  ∑ X ∈ univ.filter (fun X : State G => v ∉ X.val), weight G u X * f X

omit [Fintype V] in
theorem wpos (hu : ∀ i, 0 < u i) (X : State G) :
    0 ≤ weight G u X := prod_nonneg fun i _ => (hu i).le

theorem epos (hu : ∀ i, 0 < u i) (g : Field G) (X : State G) :
    0 ≤ eAt G u g X := sum_nonneg fun i _ => mul_nonneg (hu i).le (sq_nonneg _)

theorem cpos (hu : ∀ i, 0 < u i) (g : Field G) (X : State G) :
    0 ≤ cAt G u g X := sum_nonneg fun i _ => sum_nonneg fun j _ => square_nonneg G u hu g X i j

theorem base_le (hu : ∀ i, 0 < u i) {f : State G → ℝ} (hf : ∀ X, 0 ≤ f X) :
    baseSum G u v f ≤ raw G u f :=
  sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun X _ _ => mul_nonneg (wpos G u hu X) (hf X))

private theorem sum_over_erasure (v : V) (F : State G → ℝ) :
    ∑ X, F X =
      ∑ X ∈ Finset.univ.filter (fun X : State G => v ∉ X.val), ∑ Y ∈ siteFiber G v X, F Y := by
  have hm (Y : State G) (_ : Y ∈ Finset.univ) :
      eraseState G Y v ∈ Finset.univ.filter (fun X : State G => v ∉ X.val) := by
    simp [eraseState]
  rw [← Finset.sum_fiberwise_of_maps_to hm F]
  apply Finset.sum_congr rfl
  intro X hX
  simp [siteFiber, eraseState_of_absent G v X (Finset.mem_filter.mp hX).2]

theorem split_upper (hu : ∀ i, 0 < u i) {f h : State G → ℝ}
    (h0 : ∀ X, 0 ≤ h X)
    (h1 : ∀ X, ∀ hv : Available G X v, u v * f (insertState G X v hv) ≤ h X) :
    raw G u f ≤ baseSum G u v f + baseSum G u v h := by
  unfold raw baseSum
  rw [← sum_add_distrib,sum_over_erasure G v]
  refine sum_le_sum fun X hx => ?_
  rw [siteFiber_shape G v X (mem_filter.mp hx).2]
  by_cases hv : Available G X v
  · have hn : X ∉ ({insertState G X v hv} : Finset (State G)) := by
      rw [mem_singleton]
      exact fun h => hv.1 (h.symm ▸ (show v ∈ (insertState G X v hv).val from mem_insert_self _ _))
    rw [dif_pos hv,sum_insert hn,sum_singleton]
    have he : weight G u (insertState G X v hv) = u v * weight G u X := by
      simp [weight,insertState,prod_insert hv.1]
    rw [he,mul_comm (u v),mul_assoc]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (h1 X hv) (wpos G u hu X))
  · rw [dif_neg hv,sum_singleton]
    exact le_add_of_nonneg_right (mul_nonneg (wpos G u hu X) (h0 X))

theorem top_edge (hu : ∀ i, 0 < u i) {g : Field G} (hg : Legal G g)
    (h0 : ∀ X, g v X = 0) (X : State G) (hv : Available G X v) :
    u v * eAt G u g (insertState G X v hv) ≤ 2 * u v * eAt G u g X + 2 * cAt G u g X := by
  refine le_trans ?_ (add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (column_cost G u hu g X v) (by norm_num : (0:ℝ) ≤ 2)))
  unfold eAt
  rw [mul_sum,mul_sum,mul_sum,← sum_add_distrib]
  apply sum_le_sum
  intro i _
  let Y := insertState G X v hv
  have hpos := mul_pos (hu i) (hu v)
  by_cases hi : Available G Y i
  · obtain ⟨hne,hn,_⟩ := (available_insert_iff G X v i hv).mp hi
    have hz : birthGradient G (g v) i X = 0 := by
      unfold birthGradient
      split <;> simp [h0]
    have he : skew G g X i v = g i Y - g i X := by
      rw [skew,if_pos ⟨hne,hn⟩,hz,sub_zero,birthGradient,dif_pos hv]
    rw [he]
    change u v * (u i * g i Y ^ 2) ≤ _
    nlinarith only [mul_nonneg hpos.le (sq_nonneg (g i Y - 2*g i X))]
  · rw [show g i (insertState G X v hv) = 0 from hg i Y hi]
    have := hu i
    have := hu v
    simp only [zero_pow (by decide : (2:ℕ) ≠ 0),mul_zero]
    positivity

theorem residual_bound (hu : ∀ i, 0 < u i) {g : Field G} (hg : Legal G g)
    (h0 : ∀ X, g v X = 0) :
    raw G u (eAt G u g) ≤ (1 + 2*u v) * baseSum G u v (eAt G u g) + 2 * raw G u (cAt G u g) := by
  have hpos (X) : 0 ≤ 2 * u v * eAt G u g X + 2 * cAt G u g X :=
    add_nonneg (mul_nonneg (mul_nonneg (by norm_num) (hu v).le) (epos G u hu g X))
      (mul_nonneg (by norm_num) (cpos G u hu g X))
  refine (split_upper G u v hu hpos (top_edge G u v hu hg h0)).trans ?_
  refine le_trans ?_ (add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (base_le G u v hu (cpos G u hu g)) (by norm_num : (0:ℝ) ≤ 2)))
  simp only [baseSum,mul_sum,← sum_add_distrib]
  exact sum_le_sum fun X _ => le_of_eq (by ring)

end
end Transition.Local
