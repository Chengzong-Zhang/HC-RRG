import Transition.GeometryLoss
import Transition.Anchors
import Transition.RelaxedPartition
namespace Transition.Relaxed
noncomputable section
open P8Hardcore Real Filter
open Classical

/-- The estimates at every actual anchor of the prescribed size. -/
def shortAnchorProfile {n : ℕ} (G : Graph n) (d : ℕ) (s : ℝ) (σ : Bool) (β C : ℝ) :=
    ∀ S : State G, S.val.card = anchorSize n d s σ →
    ∀ b : ℝ, 0 ≤ b → b ≤ β + power d (-0.1) →
    ∀ j : ℕ, (j:ℝ) ≤ 5*N n d / L d →
      0 < W G S σ j (exp b) ∧
      |Real.log (W G S σ j (exp b)) / N n d -
        layerProfile d s (if σ then 1 else 0) (j / N n d) b| ≤ C * zeta d

def shortLayers {n : ℕ} (G : Graph n) (d : ℕ) (s : ℝ) (σ : Bool) (β C : ℝ) :=
  (∃ S : State G, S.val.card = anchorSize n d s σ) ∧ shortAnchorProfile G d s σ β C

/-- The simultaneous profile portion of R2 Lemma 5.2. -/
def ShortAnchorProfiles : Prop := ∃ C : ℝ, 0 < C ∧ ∀ᶠ d : ℕ in atTop,
  WithHighProbabilityDegree d fun _ G =>
    ∀ s, Scale d s → ∀ β, (Turn d s β → shortAnchorProfile G d s true β C) ∧
      (RelaxTurn d s β → shortAnchorProfile G d s false β C)

/-- The graph input of R2 Lemma 5.2. -/
def ShortLayers : Prop := ∃ C : ℝ, 0 < C ∧ ∀ᶠ d : ℕ in atTop,
  WithHighProbabilityDegree d fun _ G =>
    ∀ s, Scale d s → ∀ β, (Turn d s β → shortLayers G d s true β C) ∧
      (RelaxTurn d s β → shortLayers G d s false β C)

variable {d : ℕ} {s σ b a v x y R : ℝ}

theorem loss_between (hl : 0 < L d) (hv : 0 < v)
    (h : ∀ z ∈ Set.Icc (a-2*stripRadius d v) a,
      0 < z ∧ sigmaSlope d s σ b z ≤ -(L d*v)/4)
    (hx : a-2*stripRadius d v ≤ x) (hy : y ≤ a) (hxy : stripRadius d v ≤ y-x) :
    layerProfile d s σ y b + height d v / 40 ≤ layerProfile d s σ x b := by
  have hw : 0 < stripRadius d v := by unfold stripRadius; positivity
  have hlt : x < y := by linarith
  have hd (z : ℝ) (hz : z ∈ Set.Icc x y) :
      HasDerivAt (fun u => layerProfile d s σ u b) (sigmaSlope d s σ b z) z :=
    layerProfile_sigma _ _ _ _ (h z ⟨hx.trans hz.1,hz.2.trans hy⟩).1
  obtain ⟨z,hz,he⟩ := exists_hasDerivAt_eq_slope _ (sigmaSlope d s σ b) hlt
    (fun z hz => (hd z hz).continuousAt.continuousWithinAt)
    (fun z hz => hd z (Set.Ioo_subset_Icc_self hz))
  rw [eq_div_iff (sub_pos.mpr hlt).ne'] at he
  have h1 := (h z ⟨hx.trans hz.1.le,hz.2.le.trans hy⟩).2
  have hh := mul_le_mul_of_nonneg_right h1 (sub_pos.mpr hlt).le
  have ht := mul_le_mul_of_nonneg_left hxy (mul_pos hl hv).le
  have hrad := congrArg (L d*v*·) (stripRadius_zoom hl hv)
  linarith only [he,hh,ht,hrad,zoom_height hl hv]

/-- Round the left endpoint up and the right endpoint down. The last layer itself
is included even if the permitted integer step size is zero. -/
theorem lattice (hl : 0 < L d) (hv : 0 < v) (hr : 0 < R)
    (ha : a ∈ Set.Icc (1/L d) (4/L d)) (hw : 2 ≤ stripRadius d v * R)
    (h : ∀ z ∈ Set.Icc (a-2*stripRadius d v) a,
      0 < z ∧ sigmaSlope d s σ b z ≤ -(L d*v)/4) :
    ∃ i j : ℕ, i ≤ j ∧ (j:ℝ) ≤ 5*R/L d ∧
      (i:ℝ) + stripRadius d v * R / 2 ≤ j ∧
      ∀ k : ℕ, k ≤ j → (k = j ∨ j+1-⌊stripRadius d v * R / 2⌋₊ ≤ k) →
        layerProfile d s σ (k/R) b + height d v / 40 ≤ layerProfile d s σ (i/R) b := by
  let w := stripRadius d v
  let i := ⌈(a-2*w)*R⌉₊
  let j := ⌊a*R⌋₊
  have hwp : 0 < w := by unfold w stripRadius; positivity
  have hp := (h (a-2*w) ⟨le_rfl,by change a - 2*w ≤ a; linarith⟩).1
  have hi : (i:ℝ) < (a-2*w)*R+1 := Nat.ceil_lt_add_one (mul_pos hp hr).le
  have hi' : (a-2*w)*R ≤ i := Nat.le_ceil _
  have hap : 0 < a := (by positivity : 0 < 1/L d).trans_le ha.1
  have hj : (j:ℝ) ≤ a*R := Nat.floor_le (mul_pos hap hr).le
  have hj' : a*R < j+1 := Nat.lt_floor_add_one _
  change 2 ≤ w*R at hw
  have hwidth : (i:ℝ) + w*R/2 ≤ j := by linarith
  refine ⟨i,j, Nat.cast_le (α:=ℝ) |>.mp (by linarith), ?_,hwidth,?_⟩
  · have h1 := mul_le_mul_of_nonneg_right ha.2 hr.le
    rw [div_mul_eq_mul_div] at h1
    exact (hj.trans h1).trans (div_le_div_of_nonneg_right (by linarith) hl.le)
  · intro k hk hk'
    have hk1 : (k:ℝ) ≤ j := by exact_mod_cast hk
    have hk2 : a*R - w*R/2 ≤ k := by
      rcases hk' with rfl|hk'
      · linarith
      have ht : j+1 ≤ k + ⌊w*R/2⌋₊ := Nat.sub_le_iff_le_add.mp hk'
      have ht' : (j:ℝ)+1 ≤ k + (⌊w*R/2⌋₊:ℝ) := by exact_mod_cast ht
      linarith [Nat.floor_le (by positivity : 0 ≤ w*R/2)]
    refine loss_between hl hv h ((le_div_iff₀ hr).mpr hi') ((div_le_iff₀ hr).mpr (hk1.trans hj)) ?_
    rw [← sub_div,le_div_iff₀ hr]
    change w*R ≤ _
    linarith
end
end Transition.Relaxed
