import P8Hardcore.Bochner
import P8Hardcore.GraphEvent
import Transition.UpperGap
/- Adapted from P8Hardcore LipschitzMixing, WeightedCuts and LowActivity. -/

namespace Transition.Small
open P8Hardcore

noncomputable section
open Classical

variable {S : Type*} [Fintype S]

theorem mean_iterate_evolve (P : S → S → ℝ) (t : ℕ) (q f : S → ℝ) :
    mean ((evolve P)^[t] q) f = mean q ((step P)^[t] f) := by
  induction t generalizing f with
  | zero => rfl
  | succ t ih =>
    rw [Function.iterate_succ_apply', mean_evolve, ih, ← Function.iterate_succ_apply]

private theorem mean_pointMass (x : S) (f : S → ℝ) : mean (pointMass x) f = f x := by
  simp [mean, pointMass, eq_comm]

private theorem tv_eq_mean_test (q μ : S → ℝ) :
    ∃ f : S → ℝ, (∀ z, 0 ≤ f z ∧ f z ≤ 1) ∧
      totalVariation q μ = mean q f - mean μ f + (mean μ (fun _ => 1) - mean q (fun _ => 1)) / 2 := by
  let f (z : S) : ℝ := if μ z ≤ q z then 1 else 0
  refine ⟨f, fun z => by unfold f; split <;> norm_num, ?_⟩
  have hf (z : S) : |q z - μ z| = 2 * (q z * f z - μ z * f z) + (μ z - q z) := by
    by_cases hz : μ z ≤ q z
    · rw [abs_of_nonneg (sub_nonneg.mpr hz)]
      simp only [f, if_pos hz, mul_one]
      ring
    · rw [abs_of_nonpos (sub_nonpos.mpr (le_of_not_ge hz))]
      simp only [f, if_neg hz, mul_zero]
      ring
  simp only [totalVariation, mean, hf, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    ← Finset.mul_sum, mul_one]
  ring

/-- A Lipschitz contraction for the Markov operator gives a worst-state
TV bound when every distinct pair has distance at least one. -/
theorem tv_iterate_of_lipschitz_contraction {P : S → S → ℝ} {μ : S → ℝ}
    (hP : IsKernel P) (hrev : IsReversible μ P) (hμ : IsProbability μ)
    (dist : S → S → ℝ) (N r : ℝ) (hr : 0 ≤ r)
    (hdiag : ∀ x, dist x x = 0) (hne : ∀ x y, x ≠ y → 1 ≤ dist x y)
    (hdiam : ∀ x y, dist x y ≤ N)
    (hcontract : ∀ (L : ℝ), 0 ≤ L → ∀ f : S → ℝ,
      (∀ x y, |f x - f y| ≤ L * dist x y) →
      ∀ x y, |step P f x - step P f y| ≤ r * L * dist x y)
    (t : ℕ) (x : S) :
    totalVariation ((evolve P)^[t] (pointMass x)) μ ≤ N * r^t := by
  let q := (evolve P)^[t] (pointMass x)
  have hq : IsProbability q := by
    dsimp only [q]
    induction t with
    | zero => exact probability_pointMass x
    | succ t ih =>
      rw [Function.iterate_succ_apply']
      exact evolve_probability hP ih
  obtain ⟨f, hf, he⟩ := tv_eq_mean_test q μ
  have htest : ∀ y z, |f y - f z| ≤ dist y z := by
    intro y z
    by_cases h : y = z
    · simp [h, hdiag]
    · refine le_trans ?_ (hne y z h)
      apply abs_le.mpr
      constructor <;> linarith only [(hf y).1, (hf y).2, (hf z).1, (hf z).2]
  have hlip (s : ℕ) : ∀ y z, |((step P)^[s] f) y - ((step P)^[s] f) z| ≤ r^s * dist y z := by
    induction s with
    | zero => simpa only [Function.iterate_zero, id_eq, pow_zero, one_mul] using htest
    | succ s ih =>
      simpa only [Function.iterate_succ_apply', pow_succ'] using hcontract (r^s) (pow_nonneg hr s) _ ih
  have hstat (s : ℕ) : mean μ ((step P)^[s] f) = mean μ f := by
    induction s with
    | zero => rfl
    | succ s ih => rw [Function.iterate_succ_apply', mean_step hP hrev, ih]
  have hq₁ : mean q (fun _ => 1) = 1 := by simp [mean, hq.2]
  have hμ₁ : mean μ (fun _ => 1) = 1 := by simp [mean, hμ.2]
  rw [he, hq₁, hμ₁, sub_self, zero_div, add_zero]
  change mean ((evolve P)^[t] (pointMass x)) f - mean μ f ≤ _
  rw [mean_iterate_evolve, mean_pointMass, ← hstat t]
  let g := (step P)^[t] f
  calc
    g x - mean μ g = ∑ y, μ y * (g x - g y) := by
      simp only [mean, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hμ.2, one_mul]
    _ ≤ ∑ y, μ y * (r^t * N) := by
      apply Finset.sum_le_sum
      intro y _
      exact mul_le_mul_of_nonneg_left ((le_abs_self _).trans ((hlip t x y).trans
        (mul_le_mul_of_nonneg_left (hdiam x y) (pow_nonneg hr _)))) (hμ.1 y)
    _ = _ := by rw [← Finset.sum_mul, hμ.2, one_mul, mul_comm]

end
end Transition.Small

namespace Transition.Small
open P8Hardcore
noncomputable section
open Classical
variable {V : Type*} (G : SimpleGraph V)
theorem degreeInto_eq_row_sum (T : Finset V) (i : V) :
    (degreeInto G T i : ℝ) = ∑ j ∈ T, adjacencyEntry G i j := by
  unfold adjacencyEntry degreeInto
  rw [← Finset.sum_filter]
  simp

variable [Fintype V]
def occupyIfAvailable (X : State G) (i : V) : State G :=
  let B := eraseState G X i
  if h : Available G B i then insertState G B i h else B

theorem site_step_eq_common_coin (lam : ℝ) (hl : 0 < lam)
    (i : V) (X : State G) (f : State G → ℝ) :
    step (siteKernel G (fun _ => lam) i) f X =
      (1 - lam / (1 + lam)) * f (eraseState G X i) +
        lam / (1 + lam) * f (occupyIfAvailable G X i) := by
  let B := eraseState G X i
  let μ := hardCore G (fun _ => lam)
  have hb : i ∉ B.val := by simp [B, eraseState]
  have hμ := hardCore_pos G (fun _ => lam) (fun _ => hl) B
  rw [site_step_eq, ← siteFiber_erase G i X, siteFiber_shape G i B hb]
  by_cases h : Available G B i
  · let Y := insertState G B i h
    have hY : i ∈ Y.val := by simp [Y, insertState]
    have hBY : B ∉ ({Y} : Finset (State G)) := by
      simp only [Finset.mem_singleton]
      exact fun he => hb (he.symm ▸ hY)
    change (∑ Z ∈ (if h' : Available G B i then {B, insertState G B i h'} else {B}), μ Z * f Z) /
        (∑ Z ∈ (if h' : Available G B i then {B, insertState G B i h'} else {B}), μ Z) = _
    have hproposal : occupyIfAvailable G X i = Y := dif_pos h
    rw [hproposal, dif_pos h]
    change (∑ Z ∈ {B, Y}, μ Z * f Z) / (∑ Z ∈ {B, Y}, μ Z) = (1 - lam / (1 + lam)) * f B +
      lam / (1 + lam) * f Y
    rw [Finset.sum_insert hBY, Finset.sum_insert hBY, Finset.sum_singleton, Finset.sum_singleton]
    have hw : μ Y = lam * μ B := hardCore_insert G _ B i h
    rw [hw]
    field_simp [hμ.ne', show 1 + lam ≠ 0 by positivity]
    ring
  · change (∑ Z ∈ (if h' : Available G B i then {B, insertState G B i h'} else {B}), μ Z * f Z) /
        (∑ Z ∈ (if h' : Available G B i then {B, insertState G B i h'} else {B}), μ Z) = _
    have hproposal : occupyIfAvailable G X i = B := dif_neg h
    rw [hproposal, dif_neg h, Finset.sum_singleton, Finset.sum_singleton]
    rw [mul_div_cancel_left₀ _ hμ.ne']
    ring

def occupationMismatch (X Y : State G) (i : V) : ℝ :=
  if (i ∈ X.val ↔ i ∈ Y.val) then 0 else 1

def occupationHamming (X Y : State G) : ℝ := ∑ i, occupationMismatch G X Y i

theorem occupationHamming_self (X : State G) : occupationHamming G X X = 0 := by
  simp [occupationHamming, occupationMismatch]

theorem occupationHamming_le (X Y : State G) : occupationHamming G X Y ≤ Fintype.card V := by
  calc
    _ ≤ ∑ _ : V, (1 : ℝ) := Finset.sum_le_sum fun i _ => by unfold occupationMismatch; split <;> norm_num
    _ = _ := by simp

theorem occupationHamming_one_le (X Y : State G) (hXY : X ≠ Y) : 1 ≤ occupationHamming G X Y := by
  have h : ∃ i : V, ¬(i ∈ X.val ↔ i ∈ Y.val) := by
    by_contra! hn
    exact hXY (Subtype.ext (Finset.ext hn))
  obtain ⟨i, hi⟩ := h
  have h₁ : occupationMismatch G X Y i = 1 := if_neg hi
  rw [← h₁]
  exact Finset.single_le_sum (fun j _ => by unfold occupationMismatch; split <;> norm_num) (Finset.mem_univ i)

omit [Fintype V] in
theorem eraseState_mem_of_ne (X : State G) {i j : V} (hji : j ≠ i) :
    j ∈ (eraseState G X i).val ↔ j ∈ X.val := by simp [eraseState, hji]

omit [Fintype V] in
theorem occupyIfAvailable_mem_of_ne (X : State G) {i j : V} (hji : j ≠ i) :
    j ∈ (occupyIfAvailable G X i).val ↔ j ∈ X.val := by
  unfold occupyIfAvailable
  dsimp only
  split
  · simp [insertState, hji, eraseState]
  · exact eraseState_mem_of_ne G X hji

omit [Fintype V] in
theorem occupyIfAvailable_mem (X : State G) (i : V) :
    i ∈ (occupyIfAvailable G X i).val ↔ Available G (eraseState G X i) i := by
  unfold occupyIfAvailable
  dsimp only
  by_cases h : Available G (eraseState G X i) i
  · rw [dif_pos h]
    exact iff_of_true (Finset.mem_insert_self _ _) h
  · rw [dif_neg h]
    exact iff_of_false (by simp [eraseState]) h

theorem hamming_update_eq (X Y X' Y' : State G) (i : V)
    (hX : ∀ j, j ≠ i → (j ∈ X'.val ↔ j ∈ X.val))
    (hY : ∀ j, j ≠ i → (j ∈ Y'.val ↔ j ∈ Y.val)) :
    occupationHamming G X' Y' =
      occupationHamming G X Y - occupationMismatch G X Y i + occupationMismatch G X' Y' i := by
  unfold occupationHamming
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i)]
  rw [← Finset.sum_erase_add (Finset.univ : Finset V) (occupationMismatch G X Y) (Finset.mem_univ i)]
  have he : ∑ j ∈ Finset.univ.erase i, occupationMismatch G X' Y' j =
      ∑ j ∈ Finset.univ.erase i, occupationMismatch G X Y j :=
    Finset.sum_congr rfl fun j hj => by
      have hji := Finset.ne_of_mem_erase hj
      simp only [occupationMismatch, hX j hji, hY j hji]
  rw [he]
  ring

theorem mismatch_after_proposal_le (X Y : State G) (i : V) :
    occupationMismatch G (occupyIfAvailable G X i) (occupyIfAvailable G Y i) i ≤
      ∑ j, adjacencyEntry G i j * occupationMismatch G X Y j := by
  have hm (j : V) : 0 ≤ adjacencyEntry G i j * occupationMismatch G X Y j := by
    unfold adjacencyEntry occupationMismatch
    split_ifs <;> norm_num
  unfold occupationMismatch
  simp only [occupyIfAvailable_mem]
  by_cases he : Available G (eraseState G X i) i ↔ Available G (eraseState G Y i) i
  · rw [if_pos he]
    exact Finset.sum_nonneg fun j _ => hm j
  · rw [if_neg he]
    have hd : ∃ j, G.Adj i j ∧ ¬(j ∈ X.val ↔ j ∈ Y.val) := by
      by_contra! hn
      apply he
      have ha (Z : State G) : Available G (eraseState G Z i) i ↔
          ∀ j, G.Adj i j → j ∉ Z.val := by
        rw [available_iff_neighbors]
        constructor
        · intro h j hj hZ
          have hji : j ≠ i := fun heq => G.loopless i (heq ▸ hj)
          exact h.2 j ((eraseState_mem_of_ne G Z hji).mpr hZ) hj
        · intro h
          refine ⟨by simp [eraseState], fun j hj hadj => h j hadj ?_⟩
          exact Finset.mem_of_mem_erase hj
      rw [ha X, ha Y]
      exact ⟨fun h j hj hy => h j hj ((hn j hj).mpr hy),
        fun h j hj hx => h j hj ((hn j hj).mp hx)⟩
    obtain ⟨j, hAdj, hmem⟩ := hd
    have hpoint : adjacencyEntry G i j * occupationMismatch G X Y j = 1 := by
      simp [adjacencyEntry, occupationMismatch, hAdj, hmem]
    change 1 ≤ ∑ k, adjacencyEntry G i k * occupationMismatch G X Y k
    exact hpoint.ge.trans (Finset.single_le_sum (fun k _ => hm k) (Finset.mem_univ j))

theorem heatBath_hamming_contraction [Nonempty V] (lam : ℝ) (hl : 0 < lam)
    {d : ℕ} (hdeg : ∀ i, degreeInto G Finset.univ i ≤ d)
    (hsmall : lam * d ≤ 1 / 2)
    (L : ℝ) (hL : 0 ≤ L) (f : State G → ℝ)
    (hf : ∀ X Y, |f X - f Y| ≤ L * occupationHamming G X Y) (X Y : State G) :
    |step (heatBath G lam) f X - step (heatBath G lam) f Y| ≤
      (1 - (2 * (Fintype.card V : ℝ))⁻¹) * L * occupationHamming G X Y := by
  let N : ℝ := Fintype.card V
  let b := lam / (1 + lam)
  let H := occupationHamming G X Y
  let c (i : V) := occupationMismatch G X Y i
  let B (i : V) := ∑ j, adjacencyEntry G i j * c j
  have hN : 0 < N := by
    change (0 : ℝ) < Fintype.card V
    exact_mod_cast Fintype.card_pos (α := V)
  have hb : 0 ≤ b := by dsimp only [b]; positivity
  have hb₁ : 0 ≤ 1 - b := sub_nonneg.mpr ((div_le_one (by positivity)).mpr (by linarith))
  have hbL : b ≤ lam := div_le_self hl.le (by linarith)
  have hH : 0 ≤ H := Finset.sum_nonneg fun j _ => by unfold occupationMismatch; split <;> norm_num
  have hsumB : (∑ i, B i) ≤ d * H := by
    unfold B
    rw [Finset.sum_comm]
    change (∑ j, ∑ i, adjacencyEntry G i j * c j) ≤ (d : ℝ) * ∑ j, c j
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro j _
    rw [← Finset.sum_mul]
    apply mul_le_mul_of_nonneg_right _ (by unfold c occupationMismatch; split <;> norm_num)
    have hAdj (i : V) : adjacencyEntry G i j = adjacencyEntry G j i := by
      unfold adjacencyEntry
      rw [G.adj_comm]
    rw [Finset.sum_congr rfl (fun i _ => hAdj i), ← degreeInto_eq_row_sum]
    exact_mod_cast hdeg j
  have hsite (i : V) :
      |step (siteKernel G (fun _ => lam) i) f X - step (siteKernel G (fun _ => lam) i) f Y| ≤
        L * (H - c i + b * B i) := by
    let E := f (eraseState G X i) - f (eraseState G Y i)
    let A := f (occupyIfAvailable G X i) - f (occupyIfAvailable G Y i)
    rw [site_step_eq_common_coin G lam hl, site_step_eq_common_coin G lam hl]
    change |(1 - b) * f (eraseState G X i) + b * f (occupyIfAvailable G X i) -
      ((1 - b) * f (eraseState G Y i) + b * f (occupyIfAvailable G Y i))| ≤ _
    have he : (1 - b) * f (eraseState G X i) + b * f (occupyIfAvailable G X i) -
        ((1 - b) * f (eraseState G Y i) + b * f (occupyIfAvailable G Y i)) = (1 - b) * E + b * A := by
      dsimp only [E, A]
      ring
    rw [he]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_nonneg hb₁, abs_of_nonneg hb]
    have hE := hf (eraseState G X i) (eraseState G Y i)
    have hA := hf (occupyIfAvailable G X i) (occupyIfAvailable G Y i)
    rw [hamming_update_eq G X Y _ _ i (fun j hj => eraseState_mem_of_ne G X hj)
      (fun j hj => eraseState_mem_of_ne G Y hj)] at hE
    rw [hamming_update_eq G X Y _ _ i (fun j hj => occupyIfAvailable_mem_of_ne G X hj)
      (fun j hj => occupyIfAvailable_mem_of_ne G Y hj)] at hA
    have hE₀ : occupationMismatch G (eraseState G X i) (eraseState G Y i) i = 0 := by
      simp [occupationMismatch, eraseState]
    change |E| ≤ L * (H - c i + _) at hE
    change |A| ≤ L * (H - c i + _) at hA
    rw [hE₀, add_zero] at hE
    have hA' := hA.trans (mul_le_mul_of_nonneg_left
      (add_le_add_left (mismatch_after_proposal_le G X Y i) (H - c i)) hL)
    exact (add_le_add (mul_le_mul_of_nonneg_left hE hb₁)
      (mul_le_mul_of_nonneg_left hA' hb)).trans_eq (by ring)
  rw [heatBath_step_eq G lam hl, heatBath_step_eq G lam hl, ← sub_div, abs_div, abs_of_pos hN,
    ← Finset.sum_sub_distrib]
  apply (div_le_iff₀ hN).mpr
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum (fun i _ => hsite i)).trans ?_)
  simp only [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
    nsmul_eq_mul, Finset.card_univ]
  change L * (N * H - H + b * (∑ i, B i)) ≤ (1 - (2 * N)⁻¹) * L * H * N
  have hbd : b * d ≤ 1 / 2 :=
    (mul_le_mul_of_nonneg_right hbL (Nat.cast_nonneg _)).trans hsmall
  calc
    _ ≤ L * (N * H - H + (1 / 2 : ℝ) * H) := by
      apply mul_le_mul_of_nonneg_left _ hL
      apply add_le_add_left
      exact (mul_le_mul_of_nonneg_left hsumB hb).trans
        (by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hbd hH)
    _ = _ := by field_simp [hN.ne']; ring

/-- The discrete heat-bath chain mixes in at most four n log(n/ε)
steps whenever the activity times the maximum degree is at most 1/2. -/
theorem heatBath_mixesBy_small_activity [Nonempty V] (lam : ℝ) (hl : 0 < lam)
    {d : ℕ} (hdeg : ∀ i, degreeInto G Finset.univ i ≤ d) (hsmall : lam * d ≤ 1 / 2)
    (ε : ℝ) (hε : 0 < ε) (hε₂ : ε ≤ 1 / 2) :
    MixesBy G lam ε (4 * (Fintype.card V : ℝ) * Real.log ((Fintype.card V : ℝ) / ε)) := by
  let N : ℝ := Fintype.card V
  let a := (2 * N)⁻¹
  let r := 1 - a
  let L := Real.log (N / ε)
  let t := ⌈2 * N * L⌉₊
  let μ := hardCore G (fun _ => lam)
  let P := heatBath G lam
  have hN : 1 ≤ N := by
    change (1 : ℝ) ≤ Fintype.card V
    exact_mod_cast (show 1 ≤ Fintype.card V from Fintype.card_pos)
  have hN₀ : 0 < N := zero_lt_one.trans_le hN
  have ha : 0 < a := by dsimp only [a]; positivity
  have hr : 0 ≤ r := sub_nonneg.mpr
    (inv_le_one_of_one_le₀ (show 1 ≤ 2 * N by linarith))
  have hratio : 2 ≤ N / ε := (le_div_iff₀ hε).mpr (by linarith)
  have hL : 1 / 2 ≤ L := by
    have ht := Real.one_sub_inv_le_log_of_pos (show (0 : ℝ) < 2 by norm_num)
    norm_num at ht
    exact ht.trans (Real.log_le_log (by norm_num) hratio)
  have hNL : 1 / 2 ≤ N * L := by
    have h := mul_le_mul hN hL (by norm_num : (0 : ℝ) ≤ 1 / 2) hN₀.le
    simpa only [one_mul] using h
  have ht : (t : ℝ) ≤ 4 * N * L := by
    have h := Nat.ceil_lt_add_one (show 0 ≤ 2 * N * L by positivity)
    change (t : ℝ) < 2 * N * L + 1 at h
    linarith only [h, hNL]
  refine ⟨t, ht, fun X => ?_⟩
  have hP : IsKernel P := ⟨heatBath_nonneg G lam hl, heatBath_sum G lam hl⟩
  have hμ : IsProbability μ := ⟨fun X => (hardCore_pos G _ (fun _ => hl) X).le,
    hardCore_sum G _ (fun _ => hl.le)⟩
  have hb := tv_iterate_of_lipschitz_contraction hP (heatBath_balance G lam hl) hμ
    (occupationHamming G) N r hr (occupationHamming_self G) (occupationHamming_one_le G)
    (occupationHamming_le G) (heatBath_hamming_contraction G lam hl hdeg hsmall) t X
  refine hb.trans ?_
  have hp : r^t ≤ Real.exp (-(t : ℝ) * a) := by
    rw [show -(t : ℝ) * a = (t : ℝ) * (-a) by ring, Real.exp_nat_mul]
    exact pow_le_pow_left₀ hr (by simpa only [r, sub_eq_add_neg, add_comm] using Real.add_one_le_exp (-a)) t
  have htl : L ≤ (t : ℝ) * a := by
    have h := mul_le_mul_of_nonneg_right (Nat.le_ceil (2 * N * L)) ha.le
    change 2 * N * L * a ≤ (t : ℝ) * a at h
    rw [show 2 * N * L * a = L by dsimp only [a]; field_simp [hN₀.ne']] at h
    exact h
  calc
    _ ≤ N * Real.exp (-(t : ℝ) * a) := mul_le_mul_of_nonneg_left hp hN₀.le
    _ ≤ N * Real.exp (-L) := mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (by linarith only [htl])) hN₀.le
    _ = ε := by
      dsimp only [L]
      rw [Real.exp_neg, Real.exp_log (div_pos hN₀ hε), inv_div]
      field_simp [hN₀.ne']

end
end Transition.Small

namespace Transition.Small
open P8Hardcore Finset
noncomputable section
open Classical
variable {V : Type} [Fintype V] [Nonempty V] (G : SimpleGraph V) {z : ℝ}

def jointStep (z : ℝ) (F : State G → State G → ℝ) (X Y : State G) :=
  (∑ i, ((1 - z/(1+z)) * F (eraseState G X i) (eraseState G Y i) +
    z/(1+z) * F (occupyIfAvailable G X i) (occupyIfAvailable G Y i))) / Fintype.card V

theorem joint_left (hz : 0 < z) (f : State G → ℝ) (X Y : State G) :
    jointStep G z (fun A _ => f A) X Y = step (heatBath G z) f X := by
  simp only [jointStep,heatBath_step_eq G z hz,site_step_eq_common_coin G z hz]

theorem joint_right (hz : 0 < z) (f : State G → ℝ) (X Y : State G) :
    jointStep G z (fun _ B => f B) X Y = step (heatBath G z) f Y := by
  simp only [jointStep,heatBath_step_eq G z hz,site_step_eq_common_coin G z hz]

theorem joint_hamming (hz : 0 < z) {d : ℕ} (hd : ∀ i, degreeInto G univ i ≤ d)
    (X Y : State G) :
    jointStep G z (occupationHamming G) X Y ≤
      (1 - (1 - z/(1+z)*d)/Fintype.card V) * occupationHamming G X Y := by
  let N : ℝ := Fintype.card V
  let b := z / (1 + z)
  let H := occupationHamming G X Y
  let c (i : V) := occupationMismatch G X Y i
  let B (i : V) := ∑ j, adjacencyEntry G i j * c j
  have hN : 0 < N := Nat.cast_pos.mpr Fintype.card_pos
  have hb : 0 ≤ b := by dsimp only [b]; positivity
  have hsumB : (∑ i, B i) ≤ d * H := by
    unfold B
    rw [sum_comm]
    change (∑ j, ∑ i, adjacencyEntry G i j * c j) ≤ (d : ℝ) * ∑ j, c j
    rw [mul_sum]
    apply sum_le_sum
    intro j _
    rw [← sum_mul]
    apply mul_le_mul_of_nonneg_right _ (by unfold c occupationMismatch; split <;> norm_num)
    have hAdj (i : V) : adjacencyEntry G i j = adjacencyEntry G j i := by
      unfold adjacencyEntry
      rw [G.adj_comm]
    rw [sum_congr rfl (fun i _ => hAdj i), ← degreeInto_eq_row_sum]
    exact_mod_cast hd j
  unfold jointStep
  apply (div_le_iff₀ hN).mpr
  calc
    _ ≤ ∑ i, (H - c i + b * B i) := by
      apply sum_le_sum
      intro i _
      rw [hamming_update_eq G X Y _ _ i (fun j hj => eraseState_mem_of_ne G X hj)
        (fun j hj => eraseState_mem_of_ne G Y hj),
        hamming_update_eq G X Y _ _ i (fun j hj => occupyIfAvailable_mem_of_ne G X hj)
        (fun j hj => occupyIfAvailable_mem_of_ne G Y hj)]
      have he : occupationMismatch G (eraseState G X i) (eraseState G Y i) i = 0 := by
        simp [occupationMismatch, eraseState]
      rw [he]
      have ht := mul_le_mul_of_nonneg_left (mismatch_after_proposal_le G X Y i) hb
      unfold B H c b
      unfold b at ht
      linarith only [ht]
    _ ≤ _ := by
      rw [sum_add_distrib,sum_sub_distrib,sum_const,card_univ,nsmul_eq_mul,← mul_sum]
      change N * H - H + b * (∑ i, B i) ≤ (1 - (1-b*d)/N) * H * N
      refine (add_le_add_left (mul_le_mul_of_nonneg_left hsumB hb) _).trans_eq ?_
      field_simp
      ring

end
end Transition.Small
