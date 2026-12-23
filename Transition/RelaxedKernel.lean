import Transition.RelaxedGraph
namespace Transition.Relaxed
open P8Hardcore Finset
noncomputable section
open Classical
variable {V : Type*} [Fintype V] {A B : Type*} [Fintype A] [Fintype B]

/-- Uniform site and a fresh common Bernoulli coin at the activity of that site.
The zero-vertex scan is the identity. -/
def scan (u : V → ℝ) (r : A → V → Bool → A) (x y : A) : ℝ :=
  if Fintype.card V = 0 then pointMass x y else
  (∑ i, (pointMass (r x i false) y + u i * pointMass (r x i true) y)/(1 + u i)) /
    (Fintype.card V:ℝ)

theorem pm_test (f : A → ℝ) (x : A) : (∑ y, pointMass x y * f y) = f x := by
  simp [pointMass]

theorem scan_step (u : V → ℝ) (r : A → V → Bool → A) (f : A → ℝ) (x : A) :
    step (scan u r) f x =
      if Fintype.card V = 0 then f x else
        (∑ i, (f (r x i false) + u i * f (r x i true))/(1 + u i)) / (Fintype.card V:ℝ) := by
  by_cases h : Fintype.card V = 0
  · simp only [step,scan,if_pos h,pm_test]
  simp only [step,scan,if_neg h,div_mul_eq_mul_div,Finset.sum_mul,← Finset.sum_div]
  rw [Finset.sum_comm]
  simp only [add_mul,mul_assoc,Finset.sum_add_distrib,← Finset.mul_sum,← Finset.sum_div,pm_test]

theorem scan_kernel {u : V → ℝ} (hu : ∀ i, 0 < u i) (r : A → V → Bool → A) :
    IsKernel (scan u r) := by
  constructor
  · intro x y
    unfold scan
    split
    · exact (probability_pointMass x).1 y
    · exact div_nonneg (sum_nonneg fun i _ => div_nonneg
        (add_nonneg ((probability_pointMass _).1 y)
        (mul_nonneg (hu i).le ((probability_pointMass _).1 y)))
        (add_pos zero_lt_one (hu i)).le) (Nat.cast_nonneg _)
  · intro x
    have h := scan_step u r (fun _ => 1) x
    simp only [step,mul_one] at h
    rw [h]
    split
    · rfl
    · next h =>
      have hp (i : V) : 1+u i ≠ 0 := (add_pos zero_lt_one (hu i)).ne'
      simp only [fun i => div_self (hp i),sum_const,card_univ,nsmul_eq_mul,mul_one]
      exact div_self (Nat.cast_ne_zero.mpr h)

theorem scan_map (u : V → ℝ) (r : A → V → Bool → A) (s : B → V → Bool → B)
    (f : A → B) (hf : ∀ x i c, f (r x i c) = s (f x) i c) (x : A) (g : B → ℝ) :
    step (scan u r) (g ∘ f) x = step (scan u s) g (f x) := by
  rw [scan_step,scan_step]
  simp only [Function.comp_apply,hf]

theorem scan_preserves (u : V → ℝ) (r : A → V → Bool → A) (R : A → Prop)
    (h : ∀ x i c, R x → R (r x i c)) (x y : A) (hx : R x) (hxy : 0 < scan u r x y) : R y := by
  by_contra hy
  have hn (i : V) (c : Bool) : r x i c ≠ y := fun e => hy (e ▸ h x i c hx)
  have hne : x ≠ y := fun e => hy (e ▸ hx)
  simp [scan,pointMass,hn,hne] at hxy

variable (G : SimpleGraph V)

theorem site_formula (u : V → ℝ) (hu : ∀ i, 0 < u i) (i : V) (X : State G) (f : State G → ℝ) :
    step (siteKernel G u i) f X =
      (f (put G X i false) + u i * f (put G X i true))/(1+u i) := by
  let E := eraseState G X i
  have hn : i ∉ E.val := Finset.not_mem_erase _ _
  have hm := hardCore_pos G u hu E
  have hi := hu i
  have h0 : put G X i false = E := rfl
  have h1 : put G X i true = if h : Available G E i then insertState G E i h else E := rfl
  rw [site_step_eq,← siteFiber_erase,siteFiber_shape G i E hn,h0,h1]
  by_cases ha : Available G E i
  · let Z := insertState G E i ha
    have hn' : E ∉ ({Z} : Finset (State G)) := by
      intro h
      have he := mem_singleton.mp h
      exact hn (he.symm ▸ (show i ∈ Z.val from mem_insert_self _ _))
    rw [dif_pos ha,dif_pos ha,sum_insert hn',sum_insert hn',sum_singleton,sum_singleton]
    dsimp only [Z]
    rw [hardCore_insert]
    have hh : 0 < hardCore G u E + u i * hardCore G u E := by positivity
    field_simp
    <;> ring
  · rw [dif_neg ha,dif_neg ha,sum_singleton,sum_singleton]
    field_simp
    <;> ring

def bath (u : V → ℝ) := scan u (put G)

theorem bath_law {u : V → ℝ} (hu : ∀ i, 0 < u i) (X Y : State G) :
    bath G u X Y =
      if Fintype.card V = 0 then pointMass X Y else
        (∑ i, siteKernel G u i X Y)/(Fintype.card V:ℝ) := by
  let f (Z : State G) : ℝ := if Z = Y then 1 else 0
  have he (P : State G → State G → ℝ) : step P f X = P X Y := by simp [step,f]
  rw [← he (bath G u), bath,scan_step]
  split
  · by_cases h : X = Y <;> simp [f,pointMass,h]
  · congr 1
    exact sum_congr rfl fun i _ => (site_formula G u hu i X f).symm.trans (he _)

theorem bath_stationary {u : V → ℝ} (hu : ∀ i, 0 < u i) :
    evolve (bath G u) (hardCore G u) = hardCore G u := by
  have hrev (X Y : State G) :
      hardCore G u X * bath G u X Y = hardCore G u Y * bath G u Y X := by
    rw [bath_law G hu,bath_law G hu]
    split
    · by_cases he : X = Y <;> simp [pointMass,he,Ne.symm]
    · rw [← mul_div_assoc,← mul_div_assoc,mul_sum,mul_sum]
      exact congrArg (· / (Fintype.card V:ℝ)) (sum_congr rfl fun i _ => siteKernel_balance G u i X Y)
  funext Y
  unfold evolve
  simp only [fun X => hrev X Y,← mul_sum]
  rw [show ∑ X, bath G u Y X = 1 from (scan_kernel hu (put G)).2 Y,mul_one]

theorem bath_eq_heatBath [Nonempty V] {z : ℝ} (hz : 0 < z) :
    bath G (fun _ => z) = heatBath G z := by
  funext X Y
  rw [bath_law G (fun _ => hz)]
  simp only [heatBath,if_neg hz.ne',if_neg Fintype.card_ne_zero]

end
end Transition.Relaxed
