import Transition.SmallActivityGreenJoin
namespace Transition.Green
open P8Hardcore Finset Real Local
noncomputable section
open Classical
set_option maxHeartbeats 850000
variable {V : Type} [Fintype V] (G : SimpleGraph V) (u σ : V → ℝ)
variable {W : Type} (A : SimpleGraph W) (e : V → W)

def pad (S : Finset V) (m : ↥S → ↥S → ℝ) (i j : V) :=
  if hi : i ∈ S then if hj : j ∈ S then m ⟨i,hi⟩ ⟨j,hj⟩ else 0 else 0

omit [Fintype V] in
theorem pad_pos (S : Finset V) {m : ↥S → ↥S → ℝ} (hm : ∀ i j, 0 ≤ m i j) (i j : V) :
    0 ≤ pad S m i j := by unfold pad; split_ifs <;> first | exact le_rfl | exact hm _ _

omit [Fintype V] in
theorem pad_symm (S : Finset V) {m : ↥S → ↥S → ℝ} (hm : ∀ i j, m i j = m j i)
    (i j : V) : pad S m i j = pad S m j i := by
  by_cases hi : i ∈ S <;> by_cases hj : j ∈ S <;> simp [pad,hi,hj]
  exact hm _ _

theorem sum_subtype (S : Finset V) (f : ↥S → ℝ) :
    (∑ i : V, if hi : i ∈ S then f ⟨i,hi⟩ else 0) = ∑ i : ↥S, f i := by
  let g (i : V) := if hi : i ∈ S then f ⟨i,hi⟩ else 0
  have hh : ∑ i, g i = ∑ i ∈ S, g i :=
    (sum_subset (subset_univ S) (fun i _ hi => dif_neg hi)).symm
  refine hh.trans ?_
  rw [← sum_attach]
  apply sum_congr (show S.attach = univ from by ext i;simp)
  intro i _
  exact dif_pos i.property

theorem bil_pad (S : Finset V) (m : ↥S → ↥S → ℝ) (a b : V → ℝ) :
    bil (pad S m) a b = bil m (fun i => a i.val) (fun i => b i.val) := by
  unfold bil
  rw [← sum_subtype]
  refine sum_congr rfl fun i _ => ?_
  by_cases hi : i ∈ S
  · rw [dif_pos hi,← sum_subtype]
    exact sum_congr rfl fun j _ => by
      by_cases hj : j ∈ S <;> simp [pad,hi,hj]
  simp [pad,hi]

theorem decay_pad (S : Finset V) {m : ↥S → ↥S → ℝ} {K θ : ℝ}
    (hm : Decay A (fun i : ↥S => e i.val) m K θ) :
    Decay A e (pad S m) K θ := by
  intro k a
  have h : ∑ i : ↥S, (a i.val)^2 ≤ ∑ i, a i^2 := by
    rw [← sum_subtype]
    refine sum_le_sum fun i _ => ?_
    split
    · exact le_rfl
    exact sq_nonneg _
  refine le_trans ?_ ((hm k (fun i => a i.val)).trans
    (mul_le_mul_of_nonneg_left h (sq_nonneg _)))
  rw [← sum_subtype]
  refine sum_le_sum fun i _ => ?_
  by_cases hi : i ∈ S
  · rw [dif_pos hi,← sum_subtype]
    apply le_of_eq
    apply congrArg (fun x : ℝ => x^2)
    refine sum_congr rfl fun j _ => ?_
    by_cases hj : j ∈ S <;> simp [pad,tail,hi,hj]
  simp [pad,tail,hi]

def Certified (m : V → V → ℝ) (K θ : ℝ) :=
  (∀ i j, 0 ≤ m i j) ∧ (∀ i j, m i j = m j i) ∧ Decay A e m K θ

theorem pad_certified (S : Finset V) {m : ↥S → ↥S → ℝ} {K θ : ℝ}
    (hm : Certified A (fun i : ↥S => e i.val) m K θ) :
    Certified A e (pad S m) K θ :=
  ⟨pad_pos S hm.1,pad_symm S hm.2.1,decay_pad A e S hm.2.2⟩

theorem certified_add {m r : V → V → ℝ} {K B θ : ℝ}
    (hK : 0 ≤ K) (hB : 0 ≤ B) (hm : Certified A e m K θ) (hr : Certified A e r B θ) :
    Certified A e (fun i j => m i j + r i j) (2*(K+B)) θ :=
  ⟨fun i j => add_nonneg (hm.1 i j) (hr.1 i j),
   fun i j => by dsimp only;rw [hm.2.1 i j,hr.2.1 i j],
   decay_add A e hK hB hm.2.2 hr.2.2⟩

theorem certified_scale {m : V → V → ℝ} {K θ t : ℝ} (ht : 0 ≤ t)
    (hm : Certified A e m K θ) : Certified A e (fun i j => t*m i j) (t*K) θ := by
  refine ⟨fun i j => mul_nonneg ht (hm.1 i j),fun i j => by dsimp only;rw [hm.2.1 i j],?_⟩
  intro k a
  have he (i j) : tail A e k (fun x y => t*m x y) i j * a j = t*(tail A e k m i j * a j) := by
    unfold tail
    split <;> ring
  simp_rw [he,← mul_sum,mul_pow]
  rw [← mul_sum]
  exact (mul_le_mul_of_nonneg_left (hm.2.2 k a) (sq_nonneg t)).trans_eq (by ring)
end
end Transition.Green
#print axioms Transition.Green.pad_certified
#print axioms Transition.Green.certified_scale