import Transition.SmallActivityGreenPad
import Transition.SmallActivityGreenBlocks
namespace Transition.Green
open P8Hardcore Finset Real Local
noncomputable section
open Classical
set_option maxHeartbeats 850000
variable {V : Type} [Fintype V] (G : SimpleGraph V) (u σ : V → ℝ)
variable {W : Type} (A : SimpleGraph W) (e : V → W)
variable {G} {B C : Finset V}

def blockSum (B C : Finset V) (m : ↥B → ↥B → ℝ) (r : ↥C → ↥C → ℝ) :=
  fun i j => pad B m i j + pad C r i j

theorem split_sum (s : Split G B C) (a : V → ℝ) :
    (∑ i, a i) = (∑ i : ↥B, a i.val) + ∑ i : ↥C, a i.val := by
  rw [← sum_subtype,← sum_subtype,← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  have hh : i ∈ B ∪ C := by simp [s.cover]
  rcases mem_union.mp hh with hb|hc
  · simp [hb,show i ∉ C from fun h => disjoint_left.mp s.disjoint hb h]
  simp [hc,show i ∉ B from fun h => disjoint_left.mp s.disjoint h hc]

theorem bil_sum (m : ↥B → ↥B → ℝ) (r : ↥C → ↥C → ℝ) (a b : V → ℝ) :
    bil (blockSum B C m r) a b =
      bil m (fun i => a i.val) (fun i => b i.val) +
      bil r (fun i => a i.val) (fun i => b i.val) := by
  rw [← bil_pad,← bil_pad]
  simp only [bil,blockSum,mul_add,sum_add_distrib]

theorem sub_row (s : Split G B C) (m : ↥B → ↥B → ℝ) (r : ↥C → ↥C → ℝ)
    (k : ℕ) (a : V → ℝ) (i : ↥B) :
    (∑ j, tail A e k (blockSum B C m r) i.val j * a j) =
    ∑ j, tail A (fun x : ↥B => e x.val) k m i j * a j.val := by
  have hi : i.val ∉ C := fun h => disjoint_left.mp s.disjoint i.property h
  rw [← sum_subtype]
  refine sum_congr rfl fun j _ => ?_
  by_cases hj : j ∈ B <;> simp [tail,blockSum,pad,i.property,hi,hj]

theorem sum_certified (s : Split G B C) {m : ↥B → ↥B → ℝ} {r : ↥C → ↥C → ℝ}
    {K θ : ℝ}
    (hm : Certified A (fun i : ↥B => e i.val) m K θ)
    (hr : Certified A (fun i : ↥C => e i.val) r K θ) :
    Certified A e (blockSum B C m r) K θ := by
  have h1 := pad_certified A e B hm
  have h2 := pad_certified A e C hr
  refine ⟨fun i j => add_nonneg (h1.1 _ _) (h2.1 _ _),
    fun i j => congrArg₂ (· + ·) (h1.2.1 i j) (h2.2.1 i j),?_⟩
  intro k a
  have hs (i : ↥C) : (∑ j, tail A e k (blockSum B C m r) i.val j * a j) =
      ∑ j, tail A (fun x : ↥C => e x.val) k r i j * a j.val := by
    have he : blockSum B C m r = blockSum C B r m := by funext i j;exact add_comm _ _
    rw [he]
    exact sub_row A e s.swap r m k a i
  rw [split_sum s,split_sum s (fun i => a i ^ 2),mul_add]
  simp_rw [sub_row A e s m r k a,hs]
  exact add_le_add (hm.2.2 k (fun i => a i.val)) (hr.2.2 k (fun i => a i.val))
end
end Transition.Green
#print axioms Transition.Green.sum_certified