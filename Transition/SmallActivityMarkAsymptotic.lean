import Transition.SmallActivityMarkCapture
import Transition.SmallActivityLemma151
namespace Transition.RandomMark
open P8Hardcore Finset Real
noncomputable section
open Classical
set_option maxHeartbeats 950000
variable {θ : ℝ}
open Local Smooth Relative Filter Topology Part

def Hosts (n : ℕ → ℕ) (G : ∀ i, Graph (n i)) :=
  ∀ R : ℕ, ∀ η : ℝ, 0 < η → ∃ ρ : ℝ, 0 < ρ ∧
    ∀ᶠ i in atTop, Amp.Balls (G i) R ∧ Amp.SparseTo (G i) η (ρ*n i)

def uniform (n : ℕ → ℕ) (z : ℕ → ℝ) (i : ℕ) (_ : Fin (n i)) := z i

variable {d L : ℕ} {C P : ℝ} {n : ℕ → ℕ} {G : ∀ i, Graph (n i)} {z α : ℕ → ℝ}
  {f t : ∀ i, State (G i) → ℝ}

def Prepared (d L : ℕ) (C P : ℝ) (n : ℕ → ℕ) (G : ∀ i, Graph (n i)) (z α : ℕ → ℝ)
    (f t : ∀ i, State (G i) → ℝ) :=
  ∀ᶠ i in atTop,
    Euler (G i) (f i) (t i) d (z i) (α i) ∧
    Estimates (G i) (f i) (t i) (z i) (α i) C ∧
    Smoothing (G i) (uniform n z i) L P

theorem activity {n d : ℕ} {G : Graph n} {z α : ℝ} {f t : State G → ℝ}
    (hd : 3 ≤ d) (he : Euler G f t d z α) : 0 < z := by
  have hp : 0 < (d:ℝ) := Nat.cast_pos.mpr (by omega)
  exact lt_of_lt_of_le (by positivity) he.2.1

theorem mark_eventually (hd : 3 ≤ d) (hC : 1 ≤ C) (hP : 0 ≤ P)
    (hn : Tendsto n atTop atTop) (ha : Tendsto α atTop (𝓝 0))
    (hh : Hosts n G) (hp : Prepared d L C P n G z α f t)
    (hq : Tendsto (fun i => second (G i) (uniform n z i) (f i) /
      ((n i:ℝ)*A (G i) (uniform n z i) (f i))) atTop (𝓝 0))
    (hθ : 0 < θ) (hθ' : θ*(2*C^2) ≤ 1/2) (s : ℕ) :
    ∀ᶠ i in atTop,
      let u := uniform n z i
      U (G i) u (f i) θ (W (G i) s) ≤
        markConst d (L+1) P C (2*C^2) * θ * A (G i) u (f i) := by
  obtain ⟨N,hN⟩ := exists_nat_gt (1/θ)
  let b := ((d:ℝ)+1)^(s+2*N*(L+1))
  have hb : 0 < b := by unfold b;positivity
  let ζ := 1/(2*b)
  have hz : 0 < ζ := by unfold ζ; positivity
  obtain ⟨η,q,R,hη,hq',hpart⟩ := lemma101_proved d hd ζ hz
  obtain ⟨ρ,hρ,hg⟩ := hh R η hη
  have hb' := ha.eventually (ge_mem_nhds (show 0 < 1/b by positivity))
  have hs := hq.eventually (ge_mem_nhds (show 0 < ρ/b by positivity))
  filter_upwards [hp,hg,hb',hs,hn.eventually (eventually_gt_atTop (0:ℕ))]
    with i hi hg' hb1 hs1 hn1
  obtain ⟨he,hest,hsm⟩ := hi
  let u := uniform n z i
  have hu (j) : 0 < u j := activity hd he
  have hf (X) := (he.2.2.2.2.2.2 X).1
  have ht : Equation (G i) u (f i) (t i) :=
    fun X => (div_eq_iff (hf X).ne').mp (he.2.2.2.2.2.2 X).2.1
  have hr : RatioUpper (G i) (f i) C := fun X j h => (hest.1 X j h).2.1
  have hv := scoreBound (G i) u (f i) hu (fun _ => he.2.2.1) hf hr hC
  have hA : 0 < A (G i) u (f i) := he.2.2.2.2.2.1
  have hn0 : 0 < (n i:ℝ) := Nat.cast_pos.mpr hn1
  have had : Admissible (G i) u (f i) θ :=
    ⟨hθ.le,fun X j => (mul_le_mul_of_nonneg_left (hv X j) hθ.le).trans hθ'⟩
  obtain ⟨O,ho⟩ := hpart _ _ he.1
  refine finite_bound (G i) u (f i) hu hf had he.1 hv (by positivity) hA (t i) ht hsm hP
    (by linarith only [hC]) he.2.2.2.1 hr hest.2.2 (fun X j h => (hest.1 X j h).2.2)
    le_rfl ((div_lt_iff₀ hθ).mp hN) (b:=b) rfl hz.le (by unfold ζ;field_simp)
    (mul_pos hρ hn0) hq' ho hg'.1 hg'.2 ?_ ?_
  · rw [mul_comm]
    exact (le_div_iff₀ hb).mp hb1
  rw [div_mul_eq_mul_div,div_le_iff₀ (mul_pos hρ hn0)]
  have h1 := (div_le_div_iff₀ (mul_pos hn0 hA) hb).mp hs1
  change b * second (G i) (uniform n z i) (f i) ≤ A (G i) (uniform n z i) (f i) * (ρ*n i)
  exact (mul_comm _ _).le.trans (h1.trans_eq (by ring))
end
end Transition.RandomMark
#print axioms Transition.RandomMark.mark_eventually