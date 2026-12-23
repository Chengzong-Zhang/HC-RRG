import Transition.RelaxedStrip
import Transition.RelaxedCompact
namespace Transition.Relaxed
open P8Hardcore Finset Real
noncomputable section
open Classical

theorem drop_weight {u v R x y δ D : ℝ} (hu : 0 < u) (hv : 0 < v) (hR : 0 < R)
    (hx : |Real.log u / R - x| ≤ δ) (hy : |Real.log v / R - y| ≤ δ)
    (hdrop : D ≤ R*(y-x-2*δ)) : u ≤ exp (-D) * v := by
  rw [← Real.log_le_log_iff hu (by positivity),Real.log_mul (exp_pos _).ne' hv.ne',Real.log_exp]
  have h1 := (div_le_iff₀ hR).mp (sub_le_iff_le_add.mp (abs_le.mp hx).2)
  have h2 := (le_div_iff₀ hR).mp (le_sub_iff_add_le.mp (abs_le.mp hy).1)
  linarith

theorem sum_drop (w : ℕ → ℝ) {i j r : ℕ} {T D : ℝ}
    (hi : 0 ≤ w i) (hD : T + Real.log (4*((j:ℝ)+1)) ≤ D)
    (hw : ∀ k ∈ Icc (j+1-r) j, w k ≤ exp (-D) * w i) :
    ∑ k ∈ Icc (j+1-r) j, w k ≤ exp (-T)/4 * w i := by
  have hs : Icc (j+1-r) j ⊆ range (j+1) :=
    fun _ h => mem_range.mpr (Nat.lt_succ_of_le (mem_Icc.mp h).2)
  have h1 : ((j:ℝ)+1)*exp (-D) ≤ exp (-T)/4 := by
    have he := exp_le_exp.mpr (show Real.log (4*((j:ℝ)+1)) + -D ≤ -T by linarith)
    rw [exp_add,exp_log (by positivity)] at he
    linarith
  calc
    _ ≤ ∑ _ ∈ Icc (j+1-r) j, exp (-D)*w i := sum_le_sum hw
    _ ≤ ∑ _ ∈ range (j+1), exp (-D)*w i :=
      sum_le_sum_of_subset_of_nonneg hs fun _ _ _ => by positivity
    _ = ((j:ℝ)+1)*exp (-D)*w i := by simp [mul_assoc]
    _ ≤ _ := mul_le_mul_of_nonneg_right h1 hi

section
variable {V : Type} [Fintype V] (G : SimpleGraph V) (S : State G)

def jumpBound (ρ : ℝ) (X Y : State G) :=
  (((X.val \ Y.val).card + (Y.val \ X.val).card : ℕ) : ℝ) ≤ ρ

theorem thin_of_drop {z R ρ T D δ : ℝ} (hz : 0 < z) (hR : 0 < R) (i j : ℕ)
    (hij : i ≤ j) (hD : T + Real.log (4*((j:ℝ)+1)) ≤ D)
    (F : ℕ → ℝ)
    (hsmall : ExitPath.mass (hardCore G (fun _ => z)) (basin G S j) ≤ 1/2)
    (hi : 0 < W G S true i z) (hfi : |Real.log (W G S true i z)/R - F i| ≤ δ)
    (hk : ∀ k ∈ Icc (j+1-⌊ρ⌋₊) j,
      0 < W G S true k z ∧ |Real.log (W G S true k z)/R - F k| ≤ δ ∧
      D ≤ R*(F i-F k-2*δ)) :
    ThinCut (hardCore G (fun _ => z)) (jumpBound G ρ) T := by
  refine thin_bounded G S hz i j hij hsmall (sum_drop (fun k => W G S true k z) hi.le hD ?_)
  intro k h
  obtain ⟨hp,hf,hd⟩ := hk k h
  exact drop_weight hp hi hR hf hfi hd
end

theorem jump_eq {n : ℕ} (G : Graph n) (ρ : ℝ) :
    jumpBound G ρ = fun X Y =>
      (((X.val \ Y.val).card + (Y.val \ X.val).card : ℕ) : ℝ) ≤ ρ := by
  let r := fun (a : DecidableEq (Fin n)) (X Y : State G) =>
    letI : DecidableEq (Fin n) := a
    (((X.val \ Y.val).card + (Y.val \ X.val).card : ℕ) : ℝ) ≤ ρ
  exact congrArg r (Subsingleton.elim (fun i j => Classical.propDecidable (i = j))
    (inferInstance : DecidableEq (Fin n)))

theorem concrete_cut {n : ℕ} (G : Graph n) (z ρ T : ℝ)
    (hc : @ThinCut _ (Small.stateFintype G) (law G z) (jumpBound G ρ) T) :
    ThinCut (law G z) (fun X Y =>
      (((X.val \ Y.val).card + (Y.val \ X.val).card : ℕ) : ℝ) ≤ ρ) T := by
  rw [← jump_eq G ρ]
  exact (congrArg (fun a => @ThinCut _ a (law G z) (jumpBound G ρ) T)
    (Small.stateFintype_eq G)).mpr hc
end
end Transition.Relaxed
