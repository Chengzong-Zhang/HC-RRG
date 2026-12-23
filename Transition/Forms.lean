import P8Hardcore.Bochner

/-! Finite insertion fields. F i is a coordinate potential only for the i edge;
    there is no common primitive assumption. -/
namespace Transition
open P8Hardcore
noncomputable section
open Classical
variable {V : Type} [Fintype V] (G : SimpleGraph V)

def liftField (g : V → State G → ℝ) (i : V) (X : State G) : ℝ :=
  if i ∈ X.val then g i (eraseState G X i) else 0

def coord (F : V → State G → ℝ) (i : V) := birthGradient G (F i) i

omit [Fintype V] in
theorem realizes (g : V → State G → ℝ) (i : V) (X : State G) (hi : Available G X i) :
    coord G (liftField G g) i X = g i X := by
  rw [coord, birthGradient, dif_pos hi, liftField, liftField,
      if_pos (show i ∈ (insertState G X i hi).val from Finset.mem_insert_self _ _),
      eraseState_insert G i X hi, if_neg hi.1, sub_zero]

def dif (F : V → State G → ℝ) (i j : V) := birthGradient G (coord G F i) j

def divField (u : V → ℝ) (F : V → State G → ℝ) (X : State G) :=
  ∑ i, siteRate G u (F i) i X

def interaction (u : V → ℝ) (F : V → State G → ℝ) (X : State G) (i j : V) :=
  if i = j then (1 + u i)*u i*(coord G F i X)^2
  else if G.Adj i j then u i*u j*(coord G F i X * coord G F j X)
  else u i*u j*(dif G F i j X)^2

def curlTerm (u : V → ℝ) (F : V → State G → ℝ) (X : State G) (i j : V) :=
  if i ≠ j ∧ ¬G.Adj i j then
    u i*u j*(dif G F i j X - dif G F j i X)^2/2 else 0

def fieldSum (u : V → ℝ) (q : State G → V → V → ℝ) :=
  ∑ i, ∑ j, ∑ X, hardCore G u X * q X i j

theorem site_dual (u : V → ℝ) (hu : ∀ i, 0 < u i) (f g : State G → ℝ) (j : V) :
    (∑ X, hardCore G u X * (g X * siteRate G u f j X)) =
      ∑ X, hardCore G u X * (u j * (birthGradient G g j X * birthGradient G f j X)) := by
  have hr (X : State G) :
      siteRate G u f j X = (1 + u j) * (f X - step (siteKernel G u j) f X) := by
    rw [site_generator_rates G u hu f X j]
    by_cases hj : j ∈ X.val
    · simp [siteRate, hj]
    · by_cases h : Available G X j
      · simp only [siteRate, hj, if_false, birthGradient, dif_pos h]
        ring
      · simp [siteRate, hj, birthGradient, h]
  have hscale : 1 + u j ≠ 0 := by have := hu j; positivity
  calc
    _ = (1+u j) * mean (hardCore G u)
        (fun X => g X * (f X - step (siteKernel G u j) f X)) := by
      simp only [mean, Finset.mul_sum, hr]
      exact Finset.sum_congr rfl fun X _ => by ring
    _ = _ := by
      rw [site_birth_bilinear G u hu, ← mul_div_assoc, mul_div_cancel_left₀ _ hscale]
      apply Finset.sum_congr rfl
      intro X _
      by_cases h : Available G X j <;> simp [birthGradient,h]

def paired (u : V → ℝ) (F : V → State G → ℝ) (X : State G) (i j : V) :=
  if i = j then (1 + u i)*u i*(coord G F i X)^2
  else if G.Adj i j then u i*u j*(coord G F i X * coord G F j X)
  else u i*u j*(dif G F i j X * dif G F j i X)

omit [Fintype V] in
theorem mixed_commute (f : State G → ℝ) (i j : V) (hne : i ≠ j) (hn : ¬G.Adj i j)
    (X : State G) :
    birthGradient G (birthGradient G f i) j X = birthGradient G (birthGradient G f j) i X := by
  have hn' : ¬G.Adj j i := fun h => hn h.symm
  by_cases hi : Available G X i
  · rw [mixed_birthGradient_formula G f X j i hne.symm hn' hi]
    by_cases hj : Available G X j
    · rw [mixed_birthGradient_formula G f X i j hne hn hj,dif_pos hi,dif_pos hj]
      have he : insertState G (insertState G X j hj) i
          ((available_insert_iff G X j i hj).mpr ⟨hne,hn,hi⟩) =
          insertState G (insertState G X i hi) j
          ((available_insert_iff G X i j hi).mpr ⟨hne.symm,hn',hj⟩) :=
        Subtype.ext (Finset.insert_comm _ _ _)
      rw [he]
      ring
    · simp only [dif_neg hj, birthGradient]
  · rw [show birthGradient G (birthGradient G f j) i X = 0 from dif_neg hi]
    by_cases hj : Available G X j
    · rw [mixed_birthGradient_formula G f X i j hne hn hj, dif_neg hi]
    · exact dif_neg hj

theorem div_pair (u : V → ℝ) (hu : ∀ i, 0 < u i) (F : V → State G → ℝ) (i j : V) :
    (∑ X, hardCore G u X * (siteRate G u (F j) j X * siteRate G u (F i) i X)) =
      ∑ X, hardCore G u X * paired G u F X i j := by
  rw [site_dual G u hu]
  by_cases he : i = j
  · subst j
    apply Finset.sum_congr rfl
    intro X _
    by_cases hi : Available G X i
    · rw [show birthGradient G (siteRate G u (F i) i) i X = _ from
            (dif_pos hi).trans (siteRate_insert_difference G u (F i) X i i hi)]
      simp only [paired,coord,if_pos rfl,if_true]
      ring
    · simp [paired,coord,birthGradient,hi]
  by_cases hn : G.Adj i j
  · apply Finset.sum_congr rfl
    intro X _
    by_cases hi : Available G X i
    · rw [show birthGradient G (siteRate G u (F j) j) i X = _ from
            (dif_pos hi).trans (siteRate_insert_difference G u (F j) X i j hi)]
      simp only [paired,coord,if_neg he,if_pos hn]
      ring
    · simp [paired,coord,birthGradient,he,hn,hi]
  calc
    _ = u i * ∑ X, hardCore G u X *
        (coord G F i X * siteRate G u (birthGradient G (F j) i) j X) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro X _
      by_cases hi : Available G X i
      · rw [show birthGradient G (siteRate G u (F j) j) i X = _ from
              (dif_pos hi).trans (siteRate_insert_difference G u (F j) X i j hi)]
        simp only [coord,if_neg he,if_neg hn]
        ring
      · simp [coord,birthGradient,hi]
    _ = _ := by
      rw [site_dual G u hu, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro X _
      rw [mixed_commute G (F j) i j he hn X]
      simp only [paired,dif,coord,if_neg he,if_neg hn]
      ring

theorem hodge (u : V → ℝ) (hu : ∀ i, 0 < u i) (F : V → State G → ℝ) :
    fieldSum G u (interaction G u F) =
      normSq (hardCore G u) (divField G u F) + fieldSum G u (curlTerm G u F) := by
  have hU : normSq (hardCore G u) (divField G u F) = fieldSum G u (paired G u F) := by
    unfold normSq mean divField fieldSum
    simp_rw [← div_pair G u hu F]
    simp only [pow_two, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
  rw [hU]
  have sym (q : State G → V → V → ℝ) :
      2 * fieldSum G u q = ∑ i, ∑ j, ∑ X, hardCore G u X * (q X i j + q X j i) := by
    simp only [mul_add, Finset.sum_add_distrib, two_mul, fieldSum]
    exact congrArg (_ + ·) Finset.sum_comm
  apply mul_left_cancel₀ (show (2:ℝ) ≠ 0 by norm_num)
  rw [mul_add, sym, sym, sym]
  simp only [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
    Finset.sum_congr rfl fun X _ => ?_
  by_cases he : i = j
  · subst j; simp [interaction,paired,curlTerm]
  by_cases ha : G.Adj i j
  · simp [interaction,paired,curlTerm,he,Ne.symm he,ha,ha.symm]
  have hb : ¬G.Adj j i := fun h => ha h.symm
  simp only [interaction,paired,curlTerm,if_neg he,if_neg (Ne.symm he),if_neg ha,if_neg hb,
    if_pos (And.intro he ha),if_pos (And.intro (Ne.symm he) hb)]
  ring
end
end Transition
