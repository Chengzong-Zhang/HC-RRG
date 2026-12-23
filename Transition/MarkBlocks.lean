import Transition.InsertionTail
import P8Hardcore.UntouchedGroups
import Mathlib.Data.Finset.Sum

namespace Transition
noncomputable section
open Classical P8Hardcore
open private P8Hardcore.markSlices P8Hardcore.bernoulliWeight_univ_eq_prod
  P8Hardcore.bernoulliWeight_sum_univ P8Hardcore.bernoulliWeight_markSlices
  P8Hardcore.mem_markSlices from P8Hardcore.UntouchedGroups

variable {A B C : Type*} [Fintype A] [Fintype B] [Fintype C]

def markLaw {I : Type*} [Fintype I] (w : ℝ) (Z : Finset I) :=
  bernoulliWeight Finset.univ (fun _ => w) Z

theorem markLaw_map (e : A ≃ B) (w : ℝ) (Z : Finset A) :
    markLaw w (Z.map e.toEmbedding) = markLaw w Z := by
  simp only [markLaw,P8Hardcore.bernoulliWeight_univ_eq_prod]
  apply (Fintype.prod_equiv e _ _ ?_).symm
  intro x
  simp only [Equiv.toEmbedding_apply,Finset.mem_map_equiv,Equiv.symm_apply_apply]

theorem markLaw_sum_sides (w : ℝ) (Z : Finset (A ⊕ B)) :
    markLaw w Z = markLaw w Z.toLeft * markLaw w Z.toRight := by
  simp only [markLaw,P8Hardcore.bernoulliWeight_univ_eq_prod,Fintype.prod_sum_type,
    Finset.mem_toLeft,Finset.mem_toRight]
  congr 1 <;> apply Finset.prod_congr rfl <;> intro x _ <;> split_ifs <;> simp_all

theorem markLaw_marginal_left (w : ℝ) (F : Finset A → ℝ) :
    (∑ Z : Finset (A ⊕ B), markLaw w Z * F Z.toLeft) =
      ∑ Z : Finset A, markLaw w Z * F Z := by
  rw [Fintype.sum_equiv Finset.sumEquiv.toEquiv _ (fun Z : Finset A × Finset B =>
    markLaw w Z.1 * (F Z.1) * markLaw w Z.2)
    (fun Z => by
      change markLaw w Z * F Z.toLeft = markLaw w Z.toLeft * F Z.toLeft * markLaw w Z.toRight
      rw [markLaw_sum_sides]
      ring)]
  rw [Fintype.sum_prod_type]
  simp only [← Finset.mul_sum,markLaw,P8Hardcore.bernoulliWeight_sum_univ,mul_one]

theorem markLaw_grouped (w : ℝ) (F : (A → Finset B) → ℝ) :
    (∑ Z : Finset (A × B), markLaw w Z * F (P8Hardcore.markSlices Z)) =
      ∑ U : A → Finset B, (∏ a, markLaw w (U a)) * F U :=
  Fintype.sum_equiv P8Hardcore.markSlices _ _
    (fun _ => by rw [markLaw,P8Hardcore.bernoulliWeight_markSlices]; rfl)

def markEmbedEquiv (e : A ↪ B) : A ⊕ {x : B // x ∉ Set.range e} ≃ B :=
  (Equiv.sumCongr e.toEquivRange (Equiv.refl _)).trans (Equiv.Set.sumCompl (Set.range e))

theorem markEmbedEquiv_inl (e : A ↪ B) (x : A) : markEmbedEquiv e (.inl x) = e x := rfl

def restrictMarks (e : A ↪ B) (Z : Finset B) :=
  Finset.univ.filter fun x : A => e x ∈ Z

theorem markLaw_embedded (e : A ↪ B) (w : ℝ) (F : Finset A → ℝ) :
    (∑ Z : Finset B, markLaw w Z * F (restrictMarks e Z)) =
      ∑ Z : Finset A, markLaw w Z * F Z := by
  let m := markEmbedEquiv e
  rw [Fintype.sum_equiv m.finsetCongr.symm _
    (fun Z => markLaw w Z * F Z.toLeft) ?_,markLaw_marginal_left]
  intro Z
  let W := m.finsetCongr.symm Z
  have he : W.map m.toEmbedding = Z := m.finsetCongr.apply_symm_apply Z
  have hZ : W.toLeft = restrictMarks e Z := by
    ext x
    simp only [Finset.mem_toLeft,restrictMarks,Finset.mem_filter,Finset.mem_univ,true_and]
    rw [← he]
    have h : m (Sum.inl x) = e x := rfl
    rw [← h,Finset.mem_map_equiv,Equiv.symm_apply_apply]
  rw [← hZ]
  change markLaw w Z * F W.toLeft = markLaw w W * F W.toLeft
  rw [← markLaw_map m w W,he]

end
end Transition
