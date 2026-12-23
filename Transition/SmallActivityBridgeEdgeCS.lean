import Transition.SmallActivityBridgeLp
namespace Transition.Table
noncomputable section
open Classical P8Hardcore Finset Filter
open scoped Topology
set_option maxHeartbeats 1000000
variable {V : Type} {B : ℝ}
open Spread Local Band Empirical MeasureTheory
variable {d : ℕ} {N : V → Fin d → V} {o : V} {T : SimpleGraph V}
   {ν : Measure (Record V)} {μ : Measure (V → Bool)} {l p q : ℝ}

variable {v : V} {i : Fin d}

open scoped ENNReal InnerProductSpace
variable {D U : Set V} {f g : Record V → ℝ} {A : Set (Record V)}

variable {Ω : Type} [MeasurableSpace Ω] {m : Fin d → Measure Ω}
    {F G R S : Fin d → Ω → ℝ} {X Y : ℝ}
def edgeForm (m : Fin d → Measure Ω) (F G : Fin d → Ω → ℝ) :=
  ∑ i, ∫ x, F i x * G i x ∂m i

def edgeSquare (m : Fin d → Measure Ω) (F : Fin d → Ω → ℝ) :=
  ∑ i, ∫ x, (F i x)^2 ∂m i

def EdgeLp (m : Fin d → Measure Ω) (F : Fin d → Ω → ℝ) :=
  ∀ i, MemLp (F i) 2 (m i)

theorem edge_square_nn (m : Fin d → Measure Ω) (F : Fin d → Ω → ℝ) :
    0 ≤ edgeSquare m F := sum_nonneg fun _ _ => integral_nonneg fun _ => sq_nonneg _

theorem edge_expand (hf : EdgeLp m F) (hg : EdgeLp m G) (hr : EdgeLp m R) (hs : EdgeLp m S) :
    edgeForm m (F+R) (G+S) =
      edgeForm m F G + edgeForm m F S + edgeForm m R G + edgeForm m R S := by
  unfold edgeForm
  rw [← sum_add_distrib,← sum_add_distrib,← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  have hi (f g : Ω → ℝ) (h : MemLp f 2 (m i)) (h' : MemLp g 2 (m i)) :
      Integrable (fun t => f t * g t) (m i) := h.integrable_mul h'
  rw [← integral_add' (hi _ _ (hf i) (hg i)) (hi _ _ (hf i) (hs i)),
    ← integral_add' ((hi _ _ (hf i) (hg i)).add (hi _ _ (hf i) (hs i))) (hi _ _ (hr i) (hg i)),
    ← integral_add' (((hi _ _ (hf i) (hg i)).add (hi _ _ (hf i) (hs i))).add
      (hi _ _ (hr i) (hg i))) (hi _ _ (hr i) (hs i))]
  apply integral_congr_ae
  filter_upwards with x
  simp only [Pi.add_apply]
  ring

theorem edge_cs (hf : EdgeLp m F) (hg : EdgeLp m G) :
    -Real.sqrt (edgeSquare m F * edgeSquare m G) ≤ edgeForm m F G := by
  let x := fun i => (hf i).toLp _
  let y := fun i => (hg i).toLp _
  have he (i) : ⟪x i,y i⟫_ℝ = ∫ t, F i t * G i t ∂m i := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [(hf i).coeFn_toLp,(hg i).coeFn_toLp] with t ht ht'
    unfold x y
    rw [ht,ht',RCLike.inner_apply']
    rfl
  have hs (f : Fin d → Ω → ℝ) (h : EdgeLp m f) :
      edgeSquare m f = ∑ i, ‖(h i).toLp _‖^2 := by
    refine sum_congr rfl fun i _ => ?_
    rw [← real_inner_self_eq_norm_sq,L2.inner_def]
    apply integral_congr_ae
    filter_upwards [(h i).coeFn_toLp] with t ht
    rw [ht,RCLike.inner_apply',sq]
    rfl
  rw [hs _ hf,hs _ hg,neg_le]
  unfold edgeForm
  rw [← sum_neg_distrib]
  refine le_trans ?_ (Real.le_sqrt_of_sq_le (sum_mul_sq_le_sq_mul_sq univ (fun i => ‖x i‖) (fun i => ‖y i‖)))
  apply sum_le_sum
  intro i _
  rw [← he i]
  exact (neg_le_abs _).trans (abs_real_inner_le_norm (x i) (y i))

theorem edge_scaled (hf : EdgeLp m F) (hg : EdgeLp m G) (hl : 0 ≤ l)
    (hx : l * edgeSquare m F ≤ X) (hy : l * edgeSquare m G ≤ Y) :
    -Real.sqrt (X*Y) ≤ l * edgeForm m F G := by
  have hh := mul_le_mul_of_nonneg_left (edge_cs hf hg) hl
  rw [mul_neg,← Real.sqrt_sq hl,← Real.sqrt_mul (sq_nonneg l)] at hh
  rw [Real.sqrt_sq hl] at hh
  refine le_trans (neg_le_neg (Real.sqrt_le_sqrt ?_)) hh
  rw [show l^2 * (edgeSquare m F * edgeSquare m G) =
      l * edgeSquare m F * (l * edgeSquare m G) by ring]
  exact mul_le_mul hx hy (mul_nonneg hl (edge_square_nn _ _)) ((mul_nonneg hl (edge_square_nn _ _)).trans hx)
end
end Transition.Table
#print axioms Transition.Table.edge_scaled
#print axioms Transition.Table.edge_expand
