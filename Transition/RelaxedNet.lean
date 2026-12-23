import Transition.RelaxedMesh
namespace Transition.Relaxed
open Real Finset
noncomputable section
open Classical
variable {d : ℕ} {β b : ℝ}

def mesh (d : ℕ) (β : ℝ) : Finset ℝ :=
  insert β ((range (⌊β*d⌋₊+1)).image (fun k : ℕ => (k:ℝ)/d))

theorem mesh_endpoints (d : ℕ) (β : ℝ) : 0 ∈ mesh d β ∧ β ∈ mesh d β := by
  exact ⟨mem_insert_of_mem (mem_image.mpr ⟨0,mem_range.mpr (by omega),by simp⟩),
    mem_insert_self _ _⟩

theorem mesh_bounds (hd : 0 < d) (hβ : 0 ≤ β) (hb : b ∈ mesh d β) :
    0 ≤ b ∧ b ≤ β := by
  rcases mem_insert.mp hb with rfl|hb
  · exact ⟨hβ,le_rfl⟩
  obtain ⟨k,hk,rfl⟩ := mem_image.mp hb
  exact ⟨by positivity,(div_le_iff₀ (by positivity : 0 < (d:ℝ))).mpr
    ((Nat.cast_le.mpr (Nat.le_of_lt_succ (mem_range.mp hk))).trans (Nat.floor_le (by positivity)))⟩

theorem mesh_cover (hd : 0 < d) (hb : 0 ≤ b) (hu : b ≤ β) :
    ∃ y ∈ mesh d β, |b-y| ≤ 1/(d:ℝ) := by
  have hp : 0 < (d:ℝ) := by positivity
  have hl := Nat.floor_mono (mul_le_mul_of_nonneg_right hu hp.le)
  refine ⟨⌊b*d⌋₊/(d:ℝ),mem_insert_of_mem (mem_image.mpr
    ⟨⌊b*d⌋₊,mem_range.mpr (Nat.lt_succ_of_le hl),rfl⟩),?_⟩
  rw [abs_of_nonneg (sub_nonneg.mpr ((div_le_iff₀ hp).mpr (Nat.floor_le (by positivity)))),
    sub_le_iff_le_add,← add_div,le_div_iff₀ hp]
  linarith [Nat.lt_floor_add_one (b*d)]

theorem mesh_size (d : ℕ) (β : ℝ) : (mesh d β).card ≤ ⌊β*d⌋₊+2 := by
  apply (card_insert_le _ _).trans
  exact Nat.succ_le_succ (card_image_le.trans (card_range _).le)
end
end Transition.Relaxed
