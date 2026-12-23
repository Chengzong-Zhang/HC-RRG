import Transition.SmallActivityMarks
import Transition.SmallActivityTransfer
namespace Transition.Smooth
open P8Hardcore Finset Real Local Part
noncomputable section
open Classical
set_option maxHeartbeats 900000
variable {n d : ℕ} {a K C θ : ℝ} (G : Graph n) (u : Fin n → ℝ)

def Flip (i : Fin n) (X Y : State G) := ∀ j, j ≠ i → (j ∈ X.val ↔ j ∈ Y.val)

theorem ext_iff (B : Finset (Fin n)) (X Y : State G) :
    Y ∈ extFiber G B X ↔ ∀ j, j ∉ B → (j ∈ Y.val ↔ j ∈ X.val) := by
  simp only [extFiber,mem_filter,mem_univ,true_and]
  constructor
  · intro h j hj
    simpa only [mem_sdiff,hj,not_false_eq_true,and_true] using
      (show j ∈ Y.val \ B ↔ j ∈ X.val \ B by rw [h])
  intro h
  ext j
  by_cases hj : j ∈ B
  · simp [hj]
  simp [hj,h j hj]

theorem free_iff (B : Finset (Fin n)) (X : State G) (j : Fin n) :
    j ∈ freeSet G B X ↔ j ∈ B ∧ ∀ z, z ∈ X.val → z ∉ B → ¬ G.Adj j z := by
  rw [freeSet,mem_filter,available_iff_neighbors]
  simp only [fixedPart,mem_sdiff]
  constructor
  · exact fun h => ⟨h.1,fun z hz hzr => h.2.2 z ⟨hz,hzr⟩⟩
  exact fun h => ⟨h.1,fun hx => hx.2 h.1,fun z hz => h.2 z hz.1 hz.2⟩

theorem common_vac (R : Finset (Fin n)) (X X' : State G) (i : Fin n)
    (hf : Flip G i X X') (Y : State G) (hy : Y ∈ extFiber G R X') :
    ∃ S, S ⊆ R ∧ S ⊆ ball G 2 i ∧
      freeSet G (R \ Part.N G R i) Y = freeSet G R X \ S := by
  let T := R \ Part.N G R i
  let A := freeSet G R X
  let B := freeSet G T Y
  have hs (j) (hj : j ∉ R) (he : j ≠ i) : j ∈ X.val ↔ j ∈ Y.val :=
    (hf j he).trans (((ext_iff G R X' Y).mp hy j hj).symm)
  have sub : B ⊆ A := by
    intro j hj
    obtain ⟨ht,hj⟩ := (free_iff G T Y j).mp hj
    obtain ⟨hr,hn⟩ := mem_sdiff.mp ht
    refine (free_iff G R X j).mpr ⟨hr,fun z hz hzr h => ?_⟩
    by_cases he : z = i
    · subst z
      exact hn (mem_filter.mpr ⟨hr,h.symm⟩)
    exact hj z ((hs z hzr he).mp hz) (fun hh => hzr (mem_sdiff.mp hh).1) h
  refine ⟨A \ B,fun j hj => (mem_filter.mp (mem_sdiff.mp hj).1).1,?_,?_⟩
  · intro j hj
    obtain ⟨ha,hb⟩ := mem_sdiff.mp hj
    obtain ⟨hr,hj⟩ := (free_iff G R X j).mp ha
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    apply Classical.byContradiction
    intro hc
    have hn : ¬ G.Adj i j := fun h => hc ((close_adj h).mono (by decide))
    apply hb
    refine (free_iff G T Y j).mpr ⟨mem_sdiff.mpr ⟨hr,fun h => hn (mem_filter.mp h).2⟩,?_⟩
    intro z hz hzt hadj
    by_cases hzr : z ∈ R
    · have hm : z ∈ Part.N G R i := Classical.byContradiction fun h => hzt (mem_sdiff.mpr ⟨hzr,h⟩)
      exact hc ((close_adj (mem_filter.mp hm).2).trans (close_adj hadj.symm))
    have hne : z ≠ i := by rintro rfl;exact hn hadj.symm
    exact hj z ((hs z hzr hne).mpr hz) hzr hadj
  change B = A \ (A \ B)
  ext j
  simp only [mem_sdiff]
  exact ⟨fun h => ⟨sub h,fun hh => hh.2 h⟩,fun h => Classical.byContradiction fun hn => h.2 ⟨h.1,hn⟩⟩

theorem ball_sq (hd : DegreeLE G d) (k : ℕ) (f : Fin n → ℝ) :
    (∑ i, (∑ z ∈ ball G k i, f z)^2) ≤ (((d:ℝ)+1)^k)^2 * ∑ i, f i^2 := by
  let D := ((d:ℝ)+1)^k
  have hc (i) : ((ball G k i).card : ℝ) ≤ D := by
    unfold D
    exact_mod_cast Spread.ball_card G hd i k
  have he : (∑ i, ∑ z ∈ ball G k i, f z^2) = ∑ i, ∑ _z ∈ ball G k i, f i^2 := by
    simp only [ball,sum_filter]
    rw [sum_comm]
    exact sum_congr rfl fun i _ => sum_congr rfl fun z _ => by
      rw [show Close G k z i ↔ Close G k i z from ⟨Close.symm,Close.symm⟩]
  rw [sq (((d:ℝ)+1)^k),mul_assoc]
  refine le_trans (b := D * (∑ i, ∑ z ∈ ball G k i, f z^2)) ?_ ?_
  · rw [mul_sum]
    refine sum_le_sum fun i _ => ?_
    have hh := sum_mul_sq_le_sq_mul_sq (ball G k i) (fun _ => (1:ℝ)) f
    simp only [one_mul,one_pow,sum_const,nsmul_eq_mul,mul_one] at hh
    exact hh.trans (mul_le_mul_of_nonneg_right (hc i) (sum_nonneg fun _ _ => sq_nonneg _))
  rw [he]
  refine mul_le_mul_of_nonneg_left ?_ (by unfold D; positivity)
  rw [mul_sum]
  exact sum_le_sum fun i _ => by
    rw [sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (hc i) (sq_nonneg _)
end
end Transition.Smooth
#print axioms Transition.Smooth.common_vac
#print axioms Transition.Smooth.ball_sq