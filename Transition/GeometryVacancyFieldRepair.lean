import Transition.GeometryVacancyFieldProjectError
import Transition.GeometryVacancyFieldReferenceBounds
namespace Transition.Field
noncomputable section
open Real P8Hardcore Finset Classical Filter Vacancy
variable {C l β : ℝ} {n d : ℕ} {G : Graph n} {H : Finset (Fin n)} {p : Fin n → ℝ}

variable {q : ℝ}

def SoundSite (G : Graph n) (l : ℝ) (p : Fin n → ℝ) (i : Fin n) :=
  0 < p i ∧ (∀ j, G.Adj i j → p i+p j < 0.9) ∧ mismatch G l p i ≤ 1

def repair (G : Graph n) (l q : ℝ) (p : Fin n → ℝ) (i : Fin n) :=
  if SoundSite G l p i then p i else q

def checkCost (G : Graph n) (l : ℝ) (p : Fin n → ℝ) (i : Fin n) :=
  if SoundSite G l p i then mismatch G l p i else 1

theorem check_range (G : Graph n) (l : ℝ) (p : Fin n → ℝ) (i : Fin n) :
    0 ≤ checkCost G l p i ∧ checkCost G l p i ≤ 1 := by
  unfold checkCost
  split
  next hi => exact ⟨abs_nonneg _,hi.2.2⟩
  next => exact ⟨zero_le_one,le_rfl⟩

structure Anchor (d : ℕ) (l q : ℝ) : Prop where
  hl : 0 < l
  hu : l ≤ 1.05
  ref : Reference d l q
  low : q ≤ 0.01
  logbig : 1 ≤ L d
  high : z l q ≤ 1.5*L d

theorem anchor (w : Wide d β) (hl : 0 < l) (hu : l ≤ 1.05) (hq : Reference d l q) :
    Anchor d l q := by
  obtain ⟨_,h₁,h₂⟩ := reference_scale w hl hu hq
  have h₃ : power d (-β) ≤ tiny d β :=
    rpow_le_rpow_of_exponent_le w.one (by linarith [w.pos])
  exact ⟨hl,hu,hq,by linarith [w.negligible],w.hL,h₂⟩

namespace Anchor
variable (a : Anchor d l q)
include a

theorem theta : q ≤ l/(1+l) ∧ l/(1+l) ≤ 0.514 := by
  have hl := a.hl
  have h₁ : 0 ≤ z l q := a.ref.2.2.symm ▸
    mul_nonneg (Nat.cast_nonneg _) (a.ref.1.le.trans (phi_diag a.ref.1.le a.low).1)
  have h₂ : 0 < 1-q := by linarith [a.low]
  have h₃ := (one_le_div a.ref.1).mp ((log_nonneg_iff
    (div_pos (mul_pos hl h₂) a.ref.1)).mp h₁)
  exact ⟨(le_div_iff₀ (by positivity)).mpr (by linarith),
    (div_le_iff₀ (by positivity)).mpr (by linarith [a.hu])⟩

theorem repaired (G : Graph n) (hp : ∀ i, p i ≤ l/(1+l)) :
    LocalData G l (repair G l q p) ∧ ∀ i j, G.Adj i j →
      0.1 ≤ 1-repair G l q p i-repair G l q p j := by
  have h₁ (i) : 0 < repair G l q p i ∧ repair G l q p i ≤ l/(1+l) := by
    unfold repair
    split
    next h => exact ⟨h.1,hp i⟩
    next => exact ⟨a.ref.1,a.theta.1⟩
  have h₂ (i j) (h : G.Adj i j) : 0.1 ≤ 1-repair G l q p i-repair G l q p j := by
    unfold repair
    split_ifs with hi hj
    · linarith only [hi.2.1 j h]
    all_goals linarith only [a.low,a.theta.2,hp i,hp j]
  exact ⟨⟨a.hl,a.hu,h₁,fun i j h => by linarith only [h₂ i j h]⟩,h₂⟩

end Anchor
end
end Transition.Field
#print axioms Transition.Field.Anchor.repaired
