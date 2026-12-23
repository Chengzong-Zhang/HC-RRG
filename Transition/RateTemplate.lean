import Transition.RateCylinder

namespace Transition.Band
noncomputable section
open Real Finset Classical Filter MeasureTheory P8Hardcore
open scoped Topology
variable {V : Type} {d : ℕ} {N : V → Fin d → V} {S : Finset V}
  {z : ℕ → ℝ} {l : ℝ}

def atom (x : ↑S → Bool) (s : V → Bool) := if readSpin S s = x then (1:ℝ) else 0

/-- The old values on S together with all neighbors of the updated site
determine the before and after values of every cylinder on S. -/
def scope (N : V → Fin d → V) (i : V) (S : Finset V) := S ∪ univ.image (N i)

def delta (N : V → Fin d → V) (l : ℝ) (i : V) (x : ↑S → Bool)
    (y : ↑(scope N i S) → Bool) :=
  atom x (fillSpin _ y) - resample N l i (atom x) (fillSpin _ y)

theorem scope_read (N : V → Fin d → V) (i : V) (S : Finset V) (s : V → Bool) :
    readSpin S (fillSpin _ (readSpin (scope N i S) s)) = readSpin S s := by
  funext j
  have hj : j.val ∈ scope N i S := mem_union_left _ j.property
  simp [readSpin,fillSpin,hj]

theorem scope_after (N : V → Fin d → V) (l : ℝ) (i : V) (S : Finset V)
    (F : (↑S → Bool) → ℝ) (s : V → Bool) :
    resample N l i (F ∘ readSpin S) (fillSpin _ (readSpin (scope N i S) s)) =
      resample N l i (F ∘ readSpin S) s := by
  let t := fillSpin _ (readSpin (scope N i S) s)
  have ht (j : V) (hj : j ∈ scope N i S) : t j = s j := by
    simp [t,fillSpin,readSpin,hj]
  have he : available N i t = available N i s := by
    unfold available
    simp_rw [fun j => ht (N i j) (mem_union_right S (mem_image_of_mem (N i) (mem_univ j)))]
  have hw (b : Bool) :
      readSpin S (Function.update t i b) = readSpin S (Function.update s i b) := by
    funext j
    by_cases hj : j.val = i
    · change Function.update t i b j.val = Function.update s i b j.val
      rw [hj,Function.update_self,Function.update_self]
    · simp only [readSpin,Function.update_of_ne hj]
      exact ht _ (mem_union_left _ j.property)
  change resample N l i (F ∘ readSpin S) t = _
  simp only [resample,Function.comp_apply,hw,decide_eq_decide.mpr (Iff.of_eq he)]

theorem delta_read (N : V → Fin d → V) (l : ℝ) (i : V) (x : ↑S → Bool) (s : V → Bool) :
    delta N l i x (readSpin _ s) = atom x s - resample N l i (atom x) s := by
  have he := scope_after N l i S (fun y => if y = x then (1:ℝ) else 0) s
  unfold delta
  exact congrArg₂ (· - ·) (by simp only [atom,scope_read]) he

theorem delta_tendsto (N : V → Fin d → V) (i : V) (x : ↑S → Bool)
    (y : ↑(scope N i S) → Bool) (hz : Tendsto z atTop (𝓝 l)) (hl : 0 ≤ l) :
    Tendsto (fun k => delta N (z k) i x y) atTop (𝓝 (delta N l i x y)) := by
  have ht := hz.div (tendsto_const_nhds.add hz) (by positivity : 1+l ≠ 0)
  exact tendsto_const_nhds.sub (((tendsto_const_nhds.sub ht).mul_const _).add (ht.mul_const _))

theorem delta_linear (N : V → Fin d → V) (l : ℝ) (i : V) (S : Finset V)
    (F : (↑S → Bool) → ℝ) (y : ↑(scope N i S) → Bool) :
    F (readSpin S (fillSpin _ y)) - resample N l i (F ∘ readSpin S) (fillSpin _ y) =
      ∑ x, F x * delta N l i x y := by
  have he (t : V → Bool) : (∑ x, F x * atom x t) = F (readSpin S t) := by
    simp [atom,mul_ite]
  simp only [delta,resample,Function.comp_apply,mul_sub,mul_add,sum_sub_distrib,
    sum_add_distrib]
  simp_rw [show ∀ (x : ↑S → Bool) (c : ℝ) (t : V → Bool),
    F x * (c * atom x t) = c * (F x * atom x t) by intro x c t; ring]
  rw [← mul_sum,← mul_sum,he,he,he]

theorem delta_mean {N : V → Fin d → V} (i : V) (S : Finset V)
    (P : ℕ → (↑(scope N i S) → Bool) → ℝ) (q : (↑(scope N i S) → Bool) → ℝ)
    (hp : Tendsto P atTop (𝓝 q)) (hz : Tendsto z atTop (𝓝 l)) (hl : 0 ≤ l)
    (h : ∀ x : ↑S → Bool, Tendsto (fun k => mean (P k) (delta N (z k) i x)) atTop (𝓝 0))
    (F : (↑S → Bool) → ℝ) :
    mean q (fun y => F (readSpin S (fillSpin _ y))) =
      mean q (fun y => resample N l i (F ∘ readSpin S) (fillSpin _ y)) := by
  have he (x : ↑S → Bool) : mean q (delta N l i x) = 0 :=
    tendsto_nhds_unique (tendsto_finset_sum univ fun y _ =>
      (tendsto_pi_nhds.mp hp y).mul (delta_tendsto N i x y hz hl)) (h x)
  apply sub_eq_zero.mp
  unfold mean
  rw [← sum_sub_distrib]
  simp_rw [← mul_sub,delta_linear N l i S F,mul_sum]
  rw [sum_comm]
  apply sum_eq_zero
  intro x _
  simp_rw [mul_left_comm (q _) (F x),← mul_sum]
  exact mul_eq_zero_of_right _ (he x)

end
end Transition.Band
#print axioms Transition.Band.delta_mean
