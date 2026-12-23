import Transition.GeometryVacancyFineHitRisk
import Transition.GeometryVacancyFineHitPaint
namespace Transition.Field.Fine.Hit
noncomputable section
open Real Finset Classical Filter Vacancy P8Hardcore
variable {n d : ℕ} {C : Type} [Fintype C]
variable {M A v δ : ℝ} {G : SimpleGraph (Fin n)} {H Y : Finset (Fin n)}

variable {w : Fin n → ℝ}

open EscapeMarks
def obs (G : Graph n) (H Y : Finset (Fin n)) (w : Fin n → ℝ) (U : ℝ → ℝ → ℝ) :=
  ∑ i : Outside H, U (vertexVacancy G w i.val) (degreeInto G Y i.val)

def count (H : Finset (Fin n)) := (Fintype.card (Outside H):ℝ)

def Prediction (d : ℕ) (q y : ℝ) (E : (ℝ → ℝ → ℝ) → ℝ) :=
  q^d-power d (-1.244) ≤ E (mean (M₀ d)) ∧ E (mean (M₀ d)) ≤ q^d ∧
  E (square (M₀ d)) ≤ power d (-1.493) ∧
  d*y*q^(d-1)-2*power d (-1.244) ≤ E (test (M₀ d) (20*L d))

theorem grid_apply (r : Large d) (hn : 0 < n)
    (hs : (H.card:ℝ) ≤ 2*N n d*L d^4) (hy : Y ⊆ H) (hy' : (d:ℝ)*Y.card ≤ 3*L d*n)
    (hw : ∀ i, 0 ≤ w i ∧ w i ≤ 0.5002) (hsw : ∀ i ∉ H, w i = 0)
    (h : tail d (slotMass G d H w) ≤ power d (-1.499))
    (U : ℝ → ℝ → ℝ) (hg : Grid d U v δ n G)
    (hu : Bounded U M A) (hv : A^2*tail d (slotMass G d H w) ≤ v) :
    ∃ E, Prediction d (1-slotMass G d H w) (slotHits G d H Y w) E ∧
      |obs G H Y (rounded d ∘ w) U - count H*E U| ≤ count H*δ := by
  obtain ⟨h₀,h₁,_⟩ := r.size hs
  have hH : H.card < n := Nat.cast_lt (α:=ℝ) |>.mp (by linarith only [h₁,Nat.cast_pos (α:=ℝ) |>.mpr hn])
  obtain ⟨p,hp,hone,hslot,hdev⟩ := hg H h₀ (paint d H Y w) (paint_blank H Y w)
  obtain ⟨h₂,h₃,h₄,h₅⟩ := inputs r.pos hH hy h₁ hy' hw hsw p hone hslot
  have hM : 0 < M₀ d := rpow_pos_of_pos r.hp _
  have he := bias p (weight d) (paintHit d) hp hone weights hM (zero_le_one.trans r.hl) h₅
  dsimp only at he
  rw [h₂,h₃,h₄] at he
  obtain ⟨_,_,_,h₆,h₇,h₈⟩ := risk_bounds r h
  have hv' := block_second (d:=d) p (weight d) (paintHit d) U hp hone weights hu
  rw [h₂] at hv'
  specialize hdev (hv'.trans hv)
  simp only [paint_weight_eq r.pos H Y hw hsw,marks_eq d G w hy] at hdev
  exact ⟨fun U => Vacancy.expectation (colorWeight (A:=Fin d) p)
    (block (weight d) (paintHit d) U),⟨(sub_le_sub_left h₆ _).trans he.1,he.2.1,
      he.2.2.1.trans h₈,(sub_le_sub_left h₇ _).trans he.2.2.2⟩,hdev⟩

def Observed (d : ℕ) (G : Graph n) (H Y : Finset (Fin n)) (w : Fin n → ℝ) :=
  let q := 1-slotMass G d H w
  let y := slotHits G d H Y w
  let rw := rounded d ∘ w
  count H*(q^d-2*power d (-1.244)) ≤ obs G H Y rw (mean (M₀ d)) ∧
  obs G H Y rw (mean (M₀ d)) ≤ count H*(q^d+power d (-1.244)) ∧
  obs G H Y rw (square (M₀ d)) ≤ count H*(2*power d (-1.493)) ∧
  count H*(d*y*q^(d-1)-3*power d (-1.244)) ≤ obs G H Y rw (test (M₀ d) (20*L d))

theorem observed (r : Large d) (hn : 0 < n)
    (hs : (H.card:ℝ) ≤ 2*N n d*L d^4) (hy : Y ⊆ H) (hy' : (d:ℝ)*Y.card ≤ 3*L d*n)
    (hw : ∀ i, 0 ≤ w i ∧ w i ≤ 0.5002) (hsw : ∀ i ∉ H, w i = 0)
    (h : tail d (slotMass G d H w) ≤ power d (-1.499))
    (hg : Event d n G) : Observed d G H Y w := by
  have hM : 0 < M₀ d := rpow_pos_of_pos r.hp _
  obtain ⟨h₁,h₂,h₃,_⟩ := risk_bounds r h
  obtain ⟨e₁,⟨he₁,he₂,_⟩,h₄⟩ := grid_apply r hn hs hy hy' hw hsw h _ hg.1 (mean_bounds hM) h₁
  obtain ⟨e₂,⟨_,_,_,he₃⟩,h₅⟩ := grid_apply r hn hs hy hy' hw hsw h _ hg.2.1
    (test_bounds hM (by linarith [r.hl])) h₂
  obtain ⟨e₃,⟨_,_,he₄,_⟩,h₆⟩ := grid_apply r hn hs hy hy' hw hsw h _ hg.2.2 (square_bounds hM) h₃
  have hc : 0 ≤ count H := Nat.cast_nonneg _
  unfold Observed
  dsimp only
  exact ⟨by linarith only [(abs_le.mp h₄).1,mul_le_mul_of_nonneg_left he₁ hc],
    by linarith only [(abs_le.mp h₄).2,mul_le_mul_of_nonneg_left he₂ hc],
    by linarith only [(abs_le.mp h₆).2,mul_le_mul_of_nonneg_left he₄ hc],
    by linarith only [(abs_le.mp h₅).1,mul_le_mul_of_nonneg_left he₃ hc]⟩

end
end Transition.Field.Fine.Hit
#print axioms Transition.Field.Fine.Hit.observed

