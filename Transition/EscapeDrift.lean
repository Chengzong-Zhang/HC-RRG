import Transition.EscapeProbe

namespace Transition.EscapeMarks
noncomputable section
open Real Finset Classical Filter P8Hardcore
variable {n d : ℕ} {w : ℝ} (G : Graph n) (S B : Finset (Fin n))

def bound (d : ℕ) := (Fintype.card (Probe d):ℝ)*limitScore d
def gain (d : ℕ) := eps d^2/(2*d)
def slack (d : ℕ) := gain d/bound d

theorem bound_pos (d : ℕ) : 0 < bound d :=
  mul_pos (Nat.cast_pos.mpr Fintype.card_pos) (by unfold limitScore; positivity)

theorem gain_pos (hd : 0 < d) : 0 < gain d := by unfold gain eps; positivity

def weighted (w : ℝ) (d : ℕ) (B : Finset (Fin n)) (v : Fin n) :=
  ∑ j : Probe d, multiplier (data G S B w d) j * probe G S j B v

theorem weighted_bound (r : SharpDegree d) (hG : ∀ i, (G.neighborSet i).ncard ≤ d)
    (w : ℝ) (v : Fin n) : |weighted G S w d B v| ≤ bound d := by
  refine (abs_sum_le_sum_abs _ _).trans ?_
  have ht (j : Probe d) :
      |multiplier (data G S B w d) j * probe G S j B v| ≤ limitScore d := by
    obtain ⟨hl,hu⟩ := mult_bounds (data G S B w d) j
    obtain ⟨h₀,h₁⟩ := markTest_bounds G S B hG j v
    unfold probe
    rw [abs_of_nonneg (mul_nonneg hl h₀)]
    exact (mul_le_of_le_one_left h₀ (by linarith [r.eps_small])).trans h₁
  simpa only [sum_const,card_univ,nsmul_eq_mul,bound] using sum_le_sum (s:=univ) fun j _ => ht j

def Precise (d n : ℕ) := ∀ x ∈ rows d, ∀ y ∈ rows d, dist x y ≤ d/N n d →
    ∀ j, |multiplier x j-multiplier y j| ≤ slack d

theorem precise_eventual (hd : 0 < d) : ∀ᶠ n in atTop, Precise d n :=
  mult_uniform d (div_pos (gain_pos hd) (bound_pos d))

theorem weighted_shift (hn : 0 < n) (r : SharpDegree d) (hp : Precise d n)
    (hG : ∀ i, (G.neighborSet i).ncard ≤ d) (hw : 0 ≤ w) (hu : w ≤ 1.05)
    (v : Fin n) (hv : v ∈ B) :
    weighted G S w d (B.erase v) v ≤
      (∑ j : Probe d, multiplier (data G S B w d) j * probe G S j (B.erase v) v) + gain d := by
  let X := data G S (B.erase v) w d
  let Y := data G S B w d
  have hs : 0 < slack d := div_pos (gain_pos r.hd) (bound_pos d)
  have ht := hp X (data_mem G S _ hw hu hn r.hd) Y (data_mem G S _ hw hu hn r.hd)
    (data_move G S B hG r.hd hn v hv w)
  unfold weighted
  rw [← sub_le_iff_le_add',← sum_sub_distrib]
  calc
    _ ≤ ∑ _ : Probe d, slack d * limitScore d := by
      refine sum_le_sum fun j _ => ?_
      rw [← sub_mul]
      obtain ⟨h₀,h₁⟩ := markTest_bounds G S (B.erase v) hG j v
      exact mul_le_mul (le_trans (le_abs_self _) (ht j)) h₁ h₀ hs.le
    _ = _ := by
      rw [sum_const,card_univ,nsmul_eq_mul,mul_left_comm]
      exact div_mul_cancel₀ _ (bound_pos d).ne'

theorem weighted_deaths (hn : 0 < n) (r : SharpDegree d) (hp : Precise d n)
    (hG : ∀ i, (G.neighborSet i).ncard ≤ d) (hw : 0 ≤ w) (hu : w ≤ 1.05) :
    deaths (weighted G S w d) B ≤
      (∑ j : Probe d, multiplier (data G S B w d) j * deaths (probe G S j) B) + n*gain d := by
  refine (sum_le_sum (fun i hi => weighted_shift G S B hn r hp hG hw hu i hi)).trans ?_
  rw [sum_add_distrib,sum_comm,sum_const,nsmul_eq_mul]
  simp only [deaths,mul_sum]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_right
    (Nat.cast_le.mpr (by simpa using card_le_univ B)) (gain_pos r.hd).le)

theorem weighted_births (w : ℝ) :
    births G S w (weighted G S w d) B =
      ∑ j : Probe d, multiplier (data G S B w d) j * births G S w (probe G S j) B := by
  unfold births weighted
  simp only [sum_mul,mul_sum,mul_assoc]
  exact sum_comm

end
end Transition.EscapeMarks
#print axioms Transition.EscapeMarks.weighted_deaths
#print axioms Transition.EscapeMarks.weighted_births
