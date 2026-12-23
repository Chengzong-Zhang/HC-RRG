import Transition.SmallActivityPullback
import Transition.SmallActivitySlice
namespace Transition.Local
open P8Hardcore Finset SimpleGraph
noncomputable section
open Classical
set_option maxHeartbeats 600000
variable {V : Type} [Fintype V] (G : SimpleGraph V) (u : V → ℝ) (v w : V)

theorem base_into (h : State (puncture G v w) → ℝ) :
    baseSum G u v (fun X => h (into G v w X)) =
      baseSum (puncture G v w) u v h := by
  unfold baseSum
  apply sum_bij' (fun X _ => into G v w X) (fun Y _ => strip G v w Y)
  · intro X hx
    exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hx).2⟩
  · intro Y hy
    exact mem_filter.mpr ⟨mem_univ _,not_mem_erase _ _⟩
  · exact fun X hx => strip_into G v w (mem_filter.mp hx).2
  · exact fun Y hy => into_strip G v w (mem_filter.mp hy).2
  · exact fun _ _ => rfl

theorem pull_curl (hu : ∀ i, 0 < u i) (g : Field G) :
    raw (puncture G v w) u (cAt (puncture G v w) u (pull G v w g)) ≤
      (1+u v) * raw G u (cAt G u g) := by
  let H := puncture G v w
  let f := cAt H u (pull G v w g)
  let h := cAt G u g
  let A Y := h (strip G v w Y)
  have hp (Y) : 0 ≤ A Y := cpos G u hu g _
  have hh (Y) : f Y ≤ A Y := sum_le_sum fun i _ =>
    sum_le_sum fun j _ => pull_square G v w u hu g Y i j
  have hx (Y) (hy : Available H Y v) : u v * f (insertState H Y v hy) ≤ u v * A Y := by
    apply mul_le_mul_of_nonneg_left _ (hu v).le
    exact (hh _).trans_eq (congrArg h (strip_vertex G v w hy))
  have h₁ : baseSum H u v f ≤ baseSum H u v A :=
    sum_le_sum fun Y _ => mul_le_mul_of_nonneg_left (hh Y) (wpos H u hu Y)
  have h₂ : baseSum H u v A = baseSum G u v h := by
    rw [← base_into G u v w A]
    refine sum_congr rfl fun X hx => ?_
    simp only [A,strip_into G v w (mem_filter.mp hx).2]
  have h₃ : baseSum H u v (fun Y => u v * A Y) = u v * baseSum H u v A := by
    simp only [baseSum,mul_sum,mul_left_comm (weight H u _) (u v)]
  refine (split_upper H u v hu (fun Y => mul_nonneg (hu v).le (hp Y)) hx).trans ?_
  rw [h₃]
  refine (add_le_add h₁ le_rfl).trans ?_
  rw [h₂,add_mul,one_mul]
  have h₄ := base_le G u v hu (cpos G u hu g)
  exact add_le_add h₄ (mul_le_mul_of_nonneg_left h₄ (hu v).le)

def extend (g : Field G) (f : State (puncture G v w) → ℝ) (X : State G) :=
  if v ∈ X.val then f (into G v w (eraseState G X v)) + g v (eraseState G X v)
  else f (into G v w X)

omit [Fintype V] in
theorem extend_vertex {g : Field G} (hg : Legal G g) (f : State (puncture G v w) → ℝ)
    (X : State G) : (g - birthGradient G (extend G v w g f)) v X = 0 := by
  by_cases h : Available G X v
  · simp only [Pi.sub_apply,birthGradient,dif_pos h,extend,
      if_pos (show v ∈ (insertState G X v h).val from mem_insert_self _ _),
      if_neg h.1,eraseState_insert]
    ring
  exact residual_legal G hg _ v X h

omit [Fintype V] in
theorem extend_match {g : Field G} (hg : Legal G g) (f : State (puncture G v w) → ℝ) (X : State G)
    (hx : v ∉ X.val) (i : V) (hi : i ≠ v) :
    (g - birthGradient G (extend G v w g f)) i X =
    (pull G v w g - birthGradient (puncture G v w) f) i (into G v w X) := by
  by_cases h : Available G X i
  · have h' := into_available G v w h
    have hm : v ∉ (insertState G X i h).val := by simp [insertState,hx,hi.symm]
    have he : into G v w (insertState G X i h) = insertState _ (into G v w X) i h' := rfl
    simp only [Pi.sub_apply,pull,if_pos (And.intro hi h'),strip_into G v w hx,birthGradient,
      dif_pos h,dif_pos h',extend,if_neg hm,if_neg hx,he]
  · have h' : ¬ Available (puncture G v w) (into G v w X) i := by
      intro h'
      have hh := strip_available G v w hi h'
      rw [strip_into G v w hx] at hh
      exact h hh
    simp [birthGradient,h,h',pull,hg i X h]

theorem base_extension (hu : ∀ i, 0 < u i) {g : Field G} (hg : Legal G g)
    (f : State (puncture G v w) → ℝ) :
    baseSum G u v (eAt G u (g - birthGradient G (extend G v w g f))) ≤
      raw (puncture G v w) u (eAt (puncture G v w) u
        (pull G v w g - birthGradient (puncture G v w) f)) := by
  refine le_trans ?_ (base_le _ u v hu (epos _ u hu _))
  rw [← base_into G u v w]
  refine sum_le_sum fun X hx => mul_le_mul_of_nonneg_left ?_ (wpos G u hu X)
  refine sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ?_ (hu i).le
  by_cases hi : i = v
  · subst i
    rw [extend_vertex G v w hg f X]
    simpa using sq_nonneg ((pull G v w g - birthGradient (puncture G v w) f) v (into G v w X))
  · exact le_of_eq (congrArg (fun a : ℝ => a ^ 2) (extend_match G v w hg f X (mem_filter.mp hx).2 i hi))

end
end Transition.Local
