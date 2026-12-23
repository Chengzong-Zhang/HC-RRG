import Transition.GeometryWeighted

namespace Transition.Field
noncomputable section
open Finset Classical

variable {I : Type} {k : I → I → ℝ} {a b e : I → ℝ} {γ : ℝ}

def form (k : I → I → ℝ) (S T : Finset I) := ∑ i ∈ S, ∑ j ∈ T, k i j

theorem form_symm (hs : ∀ i j, k i j = k j i) (S T : Finset I) :
    form k S T = form k T S := by
  unfold form
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => hs _ _

theorem form_split (hs : ∀ i j, k i j = k j i) {S T : Finset I} (h : Disjoint S T) :
    form k (S ∪ T) (S ∪ T) = form k S S+2*form k S T+form k T T := by
  have he := form_symm hs S T
  unfold form at *
  simp only [sum_union h,sum_add_distrib]
  linarith only [he]

def band (e : I → ℝ) (γ t : ℝ) (S : Finset I) := S.filter (fun i => γ*t < e i)

theorem band_step (hγ : 0 < γ) (hs : ∀ i j, k i j = k j i)
    (_ha : ∀ i, 0 ≤ a i) (_hb : ∀ i, 0 ≤ b i)
    (hnear : ∀ T : Finset I, ∀ t : ℝ, 0 ≤ t →
      (∀ i ∈ T, γ*(γ*t) < e i ∧ e i ≤ t) → |form k T T| ≤ ∑ i ∈ T, a i)
    (hfar : ∀ i, ∀ T : Finset I, (∀ j ∈ T, e j ≤ γ*e i) → |∑ j ∈ T, k i j| ≤ b i)
    (S : Finset I) {t : ℝ} (ht : 0 ≤ t) (hu : ∀ i ∈ S, e i ≤ t)
    (ht' : γ*t ≤ t)
    (ih : ∀ T ⊆ S, T = S \ band e γ t S →
      |form k T T|+2*(∑ i ∈ band e γ (γ*t) T, a i) ≤
      3*(∑ i ∈ T, a i)+2*(∑ i ∈ T, b i)) :
    |form k S S|+2*(∑ i ∈ band e γ t S, a i) ≤
      3*(∑ i ∈ S, a i)+2*(∑ i ∈ S, b i) := by
  let X := band e γ t S
  let T := S \ X
  let Y := band e γ (γ*t) T
  let Z := T \ Y
  have hx : X ⊆ S := filter_subset _ _
  have ht₀ : T ⊆ S := sdiff_subset
  have hy : Y ⊆ T := filter_subset _ _
  have hz : Z ⊆ T := sdiff_subset
  have hxy : Disjoint X Y := Disjoint.mono_right hy disjoint_sdiff
  have hxt : Disjoint X T := disjoint_sdiff
  have hxt' : X ∪ T = S := union_sdiff_of_subset hx
  have hyz : Disjoint Y Z := disjoint_sdiff
  have hyz' : Y ∪ Z = T := union_sdiff_of_subset hy
  have h₀ (i) (hi : i ∈ X ∪ Y) : γ*(γ*t) < e i ∧ e i ≤ t := by
    rcases mem_union.mp hi with h|h
    · exact ⟨(mul_le_mul_of_nonneg_left ht' hγ.le).trans_lt (mem_filter.mp h).2,hu i (hx h)⟩
    · exact ⟨(mem_filter.mp h).2,hu i (ht₀ (hy h))⟩
  have h₁ := hnear _ _ ht h₀
  have h₂ := hnear Y _ ht (fun i hi => h₀ i (mem_union_right _ hi))
  have h₃ : |form k X Z| ≤ ∑ i ∈ X, b i := by
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i hi => hfar i Z (fun j hj => ?_))
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (mem_filter.mp hi).2.le hγ.le)
    exact not_lt.mp fun h => (mem_sdiff.mp hj).2 (mem_filter.mpr ⟨hz hj,h⟩)
  have he : form k S S = form k (X ∪ Y) (X ∪ Y)-form k Y Y+2*form k X Z+form k T T := by
    have hf : form k X T = form k X Y + form k X Z := by
      conv_lhs => rw [← hyz']
      simp only [form,sum_union hyz,sum_add_distrib]
    have hh := form_split hs hxt
    rw [hxt'] at hh
    linarith only [hh,hf,form_split hs hxy]
  have h₄ := ih T ht₀ rfl
  have h₅ (f : I → ℝ) : (∑ i ∈ S, f i) = (∑ i ∈ X, f i) + ∑ i ∈ T, f i := by
    rw [← sum_union hxt,hxt']
  rw [sum_union hxy] at h₁
  rw [h₅ a,h₅ b]
  change |form k S S|+2*(∑ i ∈ X, a i) ≤ _
  change |form k T T|+2*(∑ i ∈ Y, a i) ≤ _ at h₄
  rw [← le_sub_iff_add_le,abs_le]
  constructor <;> linarith only [he,h₄,(abs_le.mp h₁).1,(abs_le.mp h₁).2,
    (abs_le.mp h₂).1,(abs_le.mp h₂).2,(abs_le.mp h₃).1,(abs_le.mp h₃).2,
    le_abs_self (form k T T),neg_le_abs (form k T T)]
end
end Transition.Field
#print axioms Transition.Field.band_step

