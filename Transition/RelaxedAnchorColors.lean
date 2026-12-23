import Transition.RelaxedAnchorTilt
import Transition.FourColor
namespace Transition.Relaxed
open Finset Real
noncomputable section
open Classical
variable {n d : ℕ}

theorem tilt_event {A P C : Type} [Fintype A] [Fintype P] [Fintype C]
    (e : P ≃ P8Hardcore.Pairing A) (f : A → C) (ok : C → C → Prop)
    (hs : ∀ x y, ok x y ↔ ok y x) (he : Even (Fintype.card A))
    (test : P → Prop) (h : ∀ p, test p ↔ ∀ x, ok (f x) (f ((e p).val x)))
    (t : C → ℝ) (ht : ∀ c, 0 ≤ t c) :
    let u := fun c => (colorCount f c : ℝ) / Fintype.card A * t c
    ((∑ p : P, if test p then (1:ℝ) else 0) / Fintype.card P) * colorWeight t f ≤
      ((Fintype.card A : ℝ)+1)^Fintype.card C *
        (∑ c : C × C, if ok c.1 c.2 then u c.1 * u c.2 else 0)^(Fintype.card A/2) := by
  refine le_trans (le_of_eq ?_) (tilt_color_even f ok hs he t ht)
  apply congrArg (· * colorWeight t f)
  unfold averageColorAccept
  apply congrArg₂ (· / ·)
  · exact Fintype.sum_equiv e _ _ fun p => if_congr (h p) rfl rfl
  · exact congrArg (fun n : ℕ => (n:ℝ)) (Fintype.card_congr e)

def anchorTilt (z : ℝ) (c : Fin 4) := if c = 0 then z^2 else if c = 3 then 1 else z

theorem anchor_color_mass {p t : ℝ} (hp : 2*p < 1) (u : Fin 4 → ℝ)
    (h0 : u 0 = t) (h1 : u 1 = p-t) (h2 : u 2 = p-t) (hs : ∑ i, u i = 1) :
    let z := (1-p)/(1-2*p)
    let q := fun c => u c * anchorTilt z c
    (∑ c : Fin 4 × Fin 4, if allowedLayerPair true c.1 c.2 then q c.1*q c.2 else 0) =
      ((1-p)^4+(t-p^2)^2)/(1-2*p)^2 := by
  have h3 : u 3 = 1-2*p+t := by
    simp [Fin.sum_univ_succ] at hs
    linarith
  have hn : 0 < 1-2*p := by linarith
  dsimp only
  rw [layer_pair_mass true (fun c => u c * anchorTilt ((1-p)/(1-2*p)) c)]
  simp [Fin.sum_univ_succ,anchorTilt,h0,h1,h2,h3]
  field_simp
  ring

theorem anchor_tilt_weight (f : Stub n d → Fin 4) {a k : ℕ}
    (h0 : colorCount f 0 = k*d)
    (h1 : colorCount f 1 = (a-k)*d)
    (h2 : colorCount f 2 = (a-k)*d)
    (hk : k ≤ a) (z : ℝ) :
    colorWeight (anchorTilt z) f = z^(2*a*d) := by
  rw [colorWeight_counts]
  simp [Fin.prod_univ_succ,anchorTilt,h0,h1,h2]
  simp only [← pow_mul,← pow_add]
  congr 1
  rw [← mul_assoc,← add_mul,← add_mul]
  congr 1
  omega
end
end Transition.Relaxed
