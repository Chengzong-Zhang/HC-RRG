import Transition.RelaxedFiber
import Transition.RelaxedLowerCost
namespace Transition.Relaxed
open Real Filter Finset P8Hardcore
noncomputable section
open Classical

def FiberWindow (d : ℕ) (σ : Bool) (J η s δ β R : ℝ) :=
  ∀ᶠ n : ℕ in atTop, Even (n*d) → ∀ b ∈ mesh d β, ∀ j : ℕ, (j:ℝ) ≤ J*N n d →
    ∀ i < j, FiberEstimate n d ⌊(s-δ)*N n d⌋₊ i σ η (b-j/N n d+((i:ℝ)+1)/N n d) R


def CoarseFibers : Prop := ∀ᶠ d : ℕ in atTop, ∀ s, Scale d s → ∀ σ : Bool,
  FiberWindow d σ 0.09 (power d (-0.302)) s (power d (-0.33)) (Real.log 1.05)
    (power d (-0.14))

def FineFibers : Prop := ∃ B : ℝ, 1 ≤ B ∧ ∀ᶠ d : ℕ in atTop,
  ∀ s, Scale d s → ∀ β, ∀ σ : Bool, (if σ then Turn d s β else RelaxTurn d s β) →
  FiberWindow d σ (5/L d) (B*L d*zeta d) s (focus d σ) (β+power d (-0.1))
    ((60*B+6)*zeta d)

theorem window_parameters {n d j i : ℕ} {J b β : ℝ} (hn : 0 < n) (hd : 0 < d)
    (hβ : 0 ≤ β) (hb : b ∈ mesh d β) (hu : J ≤ 0.09)
    (hj : (j:ℝ) ≤ J*N n d) (hi : i < j) :
    let y := b-j/N n d+((i:ℝ)+1)/N n d;
    -0.09 ≤ y ∧ y ≤ β ∧ (i:ℝ) ≤ 0.09*N n d := by
  dsimp only
  have hp : 0 < N n d := by unfold N; positivity
  obtain ⟨h0,h1⟩ := mesh_bounds hd hβ hb
  have h2 := ((div_le_iff₀ hp).mpr hj).trans hu
  have h3 : (i:ℝ)+1 ≤ j := by exact_mod_cast hi
  have h4 := div_le_div_of_nonneg_right h3 hp.le
  exact ⟨by linarith [show 0 ≤ ((i:ℝ)+1)/N n d by positivity],
    by linarith, (Nat.cast_le.mpr hi.le).trans ((div_le_iff₀ hp).mp h2)⟩
end
end Transition.Relaxed
