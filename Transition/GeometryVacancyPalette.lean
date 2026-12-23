import Transition.GeometryVacancyBias

namespace Transition.Vacancy
noncomputable section
open P8Hardcore Real Finset Classical
variable {n d : ℕ}

abbrev Palette (d : ℕ) := Option (Fin (d^3+1) × Bool)

def paintWeight (d : ℕ) : Palette d → ℝ
  | .none => 0
  | .some (a,_) => min 0.514 ((a.val:ℝ)/(d:ℝ)^3)

def paintHit (d : ℕ) : Palette d → Prop
  | .none => False
  | .some (_,a) => a = true

theorem paint_range (a : Palette d) : 0 ≤ paintWeight d a ∧ paintWeight d a ≤ 0.514 := by
  rcases a with _|⟨i,b⟩
  · norm_num [paintWeight]
  · exact ⟨le_min (by norm_num) (by positivity), min_le_left _ _⟩

theorem paint_card (hd : 2 ≤ d) : Fintype.card (Palette d) ≤ d^5 := by
  simp only [Palette,Fintype.card_option,Fintype.card_prod,Fintype.card_fin,Fintype.card_bool]
  have h₁ : 8 ≤ d^3 := Nat.pow_le_pow_left hd 3
  have h₂ : 4 ≤ d^2 := Nat.pow_le_pow_left hd 2
  rw [show d^5 = d^3*d^2 by ring]
  exact le_trans (by omega : (d^3+1)*2+1 ≤ d^3*4) (Nat.mul_le_mul_left _ h₂)

def paint (d : ℕ) (H Y : Finset (Fin n)) (w : Fin n → ℝ) (i : Fin n) : Palette d :=
  if i ∈ H then some (⟨min ⌊w i*d^3⌋₊ (d^3), Nat.lt_succ_of_le (min_le_right _ _)⟩,decide (i ∈ Y))
  else none

theorem paint_blank (H Y : Finset (Fin n)) (w : Fin n → ℝ) :
    ∀ i ∉ H, paint d H Y w i = none := fun i hi => if_neg hi

theorem paint_hit {H Y : Finset (Fin n)} (hY : Y ⊆ H) (w : Fin n → ℝ) (i : Fin n) :
    paintHit d (paint d H Y w i) ↔ i ∈ Y := by
  by_cases hi : i ∈ H
  · simp [paint,hi,paintHit]
  · simp [paint,hi,paintHit,show i ∉ Y from fun h => hi (hY h)]

theorem paint_weight (hd : 0 < d) (H Y : Finset (Fin n)) (w : Fin n → ℝ)
    (hw : ∀ i, 0 ≤ w i ∧ w i ≤ 0.514) (hs : ∀ i ∉ H, w i = 0) :
    paintWeight d ∘ paint d H Y w = rounded d ∘ w := by
  funext i
  by_cases hi : i ∈ H
  · have ha := (rounded_bounds hd (hw i).1).2.1.trans (hw i).2
    have hb : ⌊w i*d^3⌋₊ ≤ d^3 := by
      have hx : w i ≤ 1 := by linarith [(hw i).2]
      apply Nat.floor_le_of_le
      rw [Nat.cast_pow]
      exact mul_le_of_le_one_left (by positivity) hx
    simp only [Function.comp_apply,paint,if_pos hi,paintWeight,min_eq_left hb]
    exact min_eq_right ha
  · simp [paint,hi,paintWeight,hs i hi,rounded]

end
end Transition.Vacancy
#print axioms Transition.Vacancy.paint_card
#print axioms Transition.Vacancy.paint_weight
