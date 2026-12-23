import Transition.RateBandLocal

namespace Transition.Band
noncomputable section
open Filter Real MeasureTheory Finset Classical
open scoped Topology
variable {d : ℕ} {l : ℝ}

/-- Marginals from one common exterior. The inequality on a neighbor
bounds its occupation given that the root is vacant. -/
def Aligned (l : ℝ) (x : Star d) :=
  let c := l/(l+(1+l)^d)
  let θ := l/(1+l)
  c ≤ x.1 ∧ x.1 ≤ θ ∧
  (∀ j, c ≤ x.2 j ∧ x.2 j ≤ θ*(1-x.1)) ∧
  x.1*(1-x.1)^d = l*(1-x.1)*∏ j, (1-x.1-x.2 j)

theorem aligned_closed (d : ℕ) (l : ℝ) : IsClosed {x : Star d | Aligned l x} := by
  unfold Aligned
  dsimp only
  simp only [Set.setOf_and,Set.setOf_forall]
  refine IsClosed.inter (isClosed_le continuous_const continuous_fst)
    (IsClosed.inter (isClosed_le continuous_fst continuous_const) (IsClosed.inter ?_ ?_))
  · apply isClosed_iInter
    intro j
    exact IsClosed.inter (isClosed_le continuous_const (by fun_prop)) (isClosed_le
      (by fun_prop) (by fun_prop))
  · exact isClosed_eq (by fun_prop) (by fun_prop)

theorem Aligned.equation {x : Star d} (h : Aligned l x) (hl : 0 < l) : TreeEquation l x := by
  obtain ⟨hs,hs',hp,he⟩ := h
  have hc : 0 < l/(l+(1+l)^d) := by positivity
  have ht : l/(1+l) < 1 := (div_lt_one (by positivity)).mpr (by linarith)
  have ht' : 0 < l/(1+l) := by positivity
  have hx : 0 < x.1 := hc.trans_le hs
  have hk : 0 < 1-x.1 := sub_pos.mpr (hs'.trans_lt ht)
  have hv (j : Fin d) : x.2 j < 1-x.1 :=
    (hp j).2.trans_lt (mul_lt_of_lt_one_left hk ht)
  refine ⟨hx,hs',fun j => ⟨hc.trans_le (hp j).1,(hp j).2.trans
    (mul_le_of_le_one_right ht'.le (by linarith)),by linarith [hv j]⟩,?_⟩
  let q := fun j => 1-x.2 j/(1-x.1)
  have hq (j : Fin d) : 0 < q j := sub_pos.mpr ((div_lt_one hk).mpr (hv j))
  have hu : ∏ j, q j = x.1/(l*(1-x.1)) := by
    have hh (j : Fin d) : q j = (1-x.1-x.2 j)/(1-x.1) := by
      unfold q
      field_simp
    simp only [hh,prod_div_distrib,prod_const,card_univ,Fintype.card_fin]
    rw [div_eq_div_iff (by positivity) (by positivity),mul_comm]
    exact he.symm
  have hw := log_prod univ q (fun j _ => (hq j).ne')
  rw [hu,log_div hx.ne' (by positivity)] at hw
  unfold Field.z Field.phi
  rw [sum_neg_distrib,log_div (by positivity) hx.ne']
  change log (l*(1-x.1))-log x.1 = -∑ j, log (q j)
  linarith only [hw]

theorem limit_equation {Ω : Type} [MeasurableSpace Ω] {ν : Measure Ω}
    (hl : 0 < l) {x : Ω → Star d} (hx : Measurable x) {u : ℕ → Ω → Star d}
    (hu : ∀ k, ∀ᵐ ω ∂ν, Aligned l (u k ω))
    (ht : ∀ᵐ ω ∂ν, Tendsto (fun k => u k ω) atTop (𝓝 (x ω))) :
    ∀ᵐ y ∂ν.map x, TreeEquation l y := by
  have h : ∀ᵐ y ∂ν.map x, Aligned l y := by
    apply (ae_map_iff hx.aemeasurable (aligned_closed d l).measurableSet).mpr
    filter_upwards [ae_all_iff.mpr hu,ht] with ω hw hw'
    exact (aligned_closed d l).mem_of_tendsto hw' (Eventually.of_forall hw)
  exact h.mono (fun _ hy => hy.equation hl)

end
end Transition.Band
#print axioms Transition.Band.limit_equation
