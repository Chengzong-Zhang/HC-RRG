import HC_RRGInsertionCount
import HC_RRGInsertionFiber
import Transition.RelaxedLowerMesh

namespace HC_RRG.Insertion

open Classical Filter Finset Real P8Hardcore Transition Transition.Relaxed
open scoped Topology

noncomputable section

variable {n d m i : ℕ} {s δ ε A η β upper loss decay slack : ℝ} {σ : Bool}

theorem rounded_anchor {s δ ε : ℝ} (hN : 0 < N n d) (hs : δ ≤ s) (hδ : 0 ≤ δ)
    (hε : 1 ≤ N n d * ε) (hm : m = ⌊(s - δ) * N n d⌋₊) :
    (m : ℝ) ≤ s * N n d ∧ |(m : ℝ) - N n d * s| ≤ N n d * (δ + ε) := by
  have hfloor : (m : ℝ) ≤ (s - δ) * N n d := by
    rw [hm]
    exact Nat.floor_le (mul_nonneg (sub_nonneg.mpr hs) hN.le)
  have hup := hfloor.trans (mul_le_mul_of_nonneg_right (sub_le_self s hδ) hN.le)
  have hdown := Nat.lt_floor_add_one ((s - δ) * N n d)
  rw [← hm] at hdown
  have hmN : (m : ℝ) ≤ N n d * s := by simpa only [mul_comm] using hup
  rw [abs_of_nonpos (sub_nonpos.mpr hmN)]
  exact ⟨hup, by nlinarith only [hdown, hε]⟩

theorem rounded_anchor_rate (hN : 0 < N n d) (hs : δ ≤ s) (hδ : 0 ≤ δ)
    (hsL : s ≤ 2 * L d) (hε : 0 < ε) (hround : 1 ≤ N n d * ε)
    (hm : m = ⌊(s - δ) * N n d⌋₊) :
    (s - (m : ℝ) / N n d) * (1 + (m : ℝ) / (2 * N n d)) ≤ (δ + ε) * (1 + L d) := by
  obtain ⟨hu, hl⟩ := rounded_anchor hN hs hδ hround hm
  have h1 : (m : ℝ) / N n d ≤ s := (div_le_iff₀ hN).mpr hu
  have h2 : s - (m : ℝ) / N n d ≤ δ + ε := by
    have hh := (neg_le_abs ((m : ℝ) - N n d * s)).trans hl
    have hlow : s - (δ + ε) ≤ (m : ℝ) / N n d :=
      (le_div_iff₀ hN).mpr (by nlinarith only [hh])
    linarith only [hlow]
  have h3 : (m : ℝ) / (2 * N n d) ≤ L d := by
    apply (div_le_iff₀ (by positivity : 0 < 2 * N n d)).mpr
    nlinarith only [hu, mul_le_mul_of_nonneg_right hsL hN.le]
  exact mul_le_mul h2 (add_le_add_left h3 _) (by positivity)
    (add_nonneg hδ hε.le)

/-- The first moment uses an independent size slack, so anchor density may
attain the first-moment root exactly. -/
theorem upper_whp_rounded (hd : 0 < d) (hL : 100000000 ≤ L d) (hs : Scale d s)
    (hδ : 0 ≤ δ) (hδs : δ ≤ s) (hε : 0 < ε) (hSlack : 0 < slack)
    (hUpper : (δ + ε) * (1 + L d) ≤ upper - slack) :
    WithHighProbabilityDegree d fun _ G => UpperLayers G σ d s δ β upper := by
  apply mesh_whp hd hSlack β _ (fun n b j _ => upper_fail σ s δ upper n d b j)
  · intro n p hf
    unfold UpperLayers at hf
    push_neg at hf
    obtain ⟨S, hS, b, hb, j, hj, h⟩ := hf
    refine ⟨b, hb, j, mem_range.mpr (by omega), 0, mem_range.mpr (by omega), ?_⟩
    unfold upper_fail
    dsimp only
    rw [refAt_eq S.val hS]
    exact h.le.trans (upper_simple σ p S hS (exp_nonneg _))
  · filter_upwards [ready_eventually hd hε hε] with n hr he b _ j _ i _
    let m := ⌊(s - δ) * N n d⌋₊
    have hn := hr.1
    have hN : 0 < N n d := by unfold N; positivity
    have hround := (small_errors hd hr (j := 0)
      (by simpa only [Nat.cast_zero] using hN.le)).1
    have hrate := (rounded_anchor_rate hN hδs hδ (scale_sandwich hd hL hs).2.1
      hε hround (m := m) rfl).trans hUpper
    have hh := layer_reference_expectation σ m j (a := b - j / N n d) hn hd he hs
    rw [sub_add_cancel] at hh
    refine pair_markov (pairingLayerMass σ m j (exp b)) (layer_nonneg σ m j (exp_nonneg b))
      (refAt_pos (d := d) (m := m) (j := j) hn σ (b - j / N n d)) (hh.trans ?_)
    rw [mul_assoc (N n d)]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (exp_le_exp.mpr (mul_le_mul_of_nonneg_left hrate hN.le)) (by positivity))
      (refAt_pos hn σ _).le

theorem lost_markov_rounded (hd : 0 < d) (hL : 100000000 ≤ L d) (hs : Scale d s)
    (hδ : 0 ≤ δ) (hδs : δ ≤ s) (hε : 0 < ε) (hη : 0 ≤ η)
    (hE : (δ + ε) * (1 + L d) + loss + slack ≤ decay)
    (hr : Ready n d ε ε) (he : Even (n * d))
    (hm : m = ⌊(s - δ) * N n d⌋₊) {a : ℝ}
    (hf : FiberEstimate n d m i σ η (a + ((i : ℝ) + 1) / N n d) decay) :
    uniformFunctionPairingProb n d (fun p => exp (-(N n d * loss)) * refAt n d m i σ a ≤
      lost σ m i η a p) ≤ ((n : ℝ) * d + 1) ^ 4 * exp (-(N n d * slack)) := by
  have hn := hr.1
  have hN : 0 < N n d := by unfold N; positivity
  have hround := (small_errors hd hr (j := 0)
    (by simpa only [Nat.cast_zero] using hN.le)).1
  have ht := rounded_anchor_rate hN hδs hδ (scale_sandwich hd hL hs).2.1 hε hround hm
  have h : (s - (m : ℝ) / N n d) * (1 + (m : ℝ) / (2 * N n d)) ≤ -loss - slack + decay := by
    linarith only [ht, hE]
  have h1 := (lost_expectation hη hf).trans (mul_le_mul_of_nonneg_left
    (layer_reference_expectation σ m i (a := a) hn hd he hs) (exp_nonneg _))
  rw [← mul_neg]
  refine pair_markov _ (fun _ => lost_nonneg _) (refAt_pos hn σ a) (h1.trans ?_)
  rw [← mul_assoc, mul_left_comm (exp (-(N n d * decay))) (((n : ℝ) * d + 1) ^ 4),
    ← exp_add, mul_assoc (N n d)]
  refine mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (exp_le_exp.mpr ?_) (by positivity)) (refAt_pos hn σ _).le
  linarith only [mul_le_mul_of_nonneg_left h hN.le]

theorem lower_whp_rounded (hd : 1000 ≤ d) (hL : 100000000 ≤ L d) (hs : Scale d s)
    (hδ : 0 ≤ δ) (hδs : δ ≤ s) (hε : 0 < ε) (hη : 0 < η) (hη' : η ≤ 1)
    (hA : 0 < A) (hcap : A ≤ 0.09)
    (hcost : 32 * exteriorCountRate d A ≤ (d : ℝ) * η ^ 2)
    (hSlack : 0 < slack) (hE : (δ + ε) * (1 + L d) + loss + slack ≤ decay)
    (hf : FiberWindow d σ A η s δ β decay) :
    WithHighProbabilityDegree d fun _ G => LowerLayers G σ d s δ β A η loss := by
  have hd' : 0 < d := by omega
  have htest : ∀ᶠ n : ℕ in atTop, Even (n * d) → ∀ b ∈ mesh d β, ∀ j ∈ range (n + 1),
      ∀ i ∈ range (n + 1), uniformFunctionPairingProb n d
        (lower_test σ A η s δ loss n d b j i) ≤
          ((n : ℝ) * d + 1) ^ 4 * exp (-(N n d * slack)) := by
    filter_upwards [ready_eventually hd' hε hε, hf] with n hr hw he b hb j _ i _
    by_cases h : (j : ℝ) ≤ A * N n d ∧ i < j
    · exact (pairingProb_mono (fun _ t => t.2.2)).trans
        (lost_markov_rounded hd' hL hs hδ hδs hε hη.le hE hr he rfl (hw he b hb j h.1 i h.2))
    have hn : ∀ p, ¬ lower_test σ A η s δ loss n d b j i p :=
      fun _ t => h ⟨t.1, t.2.1⟩
    rw [pairingProb_as_mean]
    simp only [if_neg (hn _), sum_const_zero, zero_div]
    positivity
  have hi : WithHighProbabilityDegree d fun _ G =>
      Enough G d A η → LowerLayers G σ d s δ β A η loss :=
    mesh_whp hd' hSlack β _ (fun n => lower_test σ A η s δ loss n d)
      (fun _ p => lower_test_witness p hd' (by linarith only [hcap])) htest
  exact whp_pair hi (enough_whp_entropy hd hη hη' hA hcap hcost) (fun _ _ _ h k => h k)

/-- The rate in the tail estimate is fixed before n grows, so the
conditioning polynomial is absorbed with half the exponential margin. -/
theorem insertion_fiber_window (hd : 1000 ≤ d) (hL : 1 ≤ L d)
    (hdL : 3 * L d / d ≤ 0.0007) (hs : 0 ≤ s) (hsL : s ≤ 2 * L d)
    (hδ : 0 ≤ δ) (hδs : δ ≤ s)
    (hA : A ≤ 0.09) (hβ : 0 ≤ β) (hβ' : β ≤ log 1.05)
    (hη₀ : 0 < η) (hη : 1000 * (L d) ^ 2 / d ≤ η) (hη' : η ≤ 0.01) :
    FiberWindow d σ A η s δ β ((d : ℝ) * η ^ 2 / varianceScale s β / 32) := by
  let Q := (d : ℝ) * η ^ 2 / varianceScale s β
  have hd₀ : 0 < d := by omega
  have hQ : 0 < Q := by unfold Q varianceScale; positivity
  filter_upwards [eventually_gt_atTop (0 : ℕ),
    poly_decay d (a := Q / (32 * d)) (by positivity) (show (0 : ℝ) < 1 by norm_num)]
    with n hn hp _
  intro b hb j hj i hi S B hSB p _ hgood _
  obtain ⟨hPair, hDis⟩ := mem_filter.mp hSB
  obtain ⟨hS, hB⟩ := mem_product.mp hPair
  have hSC := (mem_powersetCard.mp hS).2
  have hBC := (mem_powersetCard.mp hB).2
  have hN : 0 < N n d := by unfold N; positivity
  let y := b - j / N n d + ((i : ℝ) + 1) / N n d
  obtain ⟨_, hy, hi'⟩ := window_parameters hn hd₀ hβ hb hA hj hi
  have hS' : (S.card : ℝ) ≤ s * N n d := by
    rw [hSC]
    exact (Nat.floor_le (mul_nonneg (sub_nonneg.mpr hδs) hN.le)).trans
      (mul_le_mul_of_nonneg_right (sub_le_self s hδ) hN.le)
  have hB' : (B.card : ℝ) ≤ 0.09 * N n d := hBC.symm ▸ hi'
  have hlevel := (insertion_numeric S B σ p hDis hn hd hL hdL
    (hS'.trans (mul_le_mul_of_nonneg_right hsL hN.le)) hB' hη
    (hη'.trans (by norm_num)) (hy.trans hβ') hgood).1
  have htail := insertion_tail_at_end S B p hDis hn hd hL hdL hs hsL hS' hB' hη hη' hy hgood
  refine ⟨?_, htail.trans ?_⟩
  · rw [insertionLevel_eq σ S B p hBC.symm]
    simpa only [neg_div] using hlevel
  change ((n : ℝ) * d + 1) * exp (-(n : ℝ) * η ^ 2 / (12 * varianceScale s β)) ≤
    exp (-(N n d * (Q / 32)))
  have hExpr : -(n : ℝ) * η ^ 2 / (12 * varianceScale s β) = -(N n d * Q / 12) := by
    have hScale : N n d * d = n := div_mul_cancel₀ _ (by positivity)
    have hq : N n d * Q = (n : ℝ) * η ^ 2 / varianceScale s β := by
      unfold Q
      rw [← mul_div_assoc, ← mul_assoc, hScale]
    rw [hq]
    ring
  rw [hExpr]
  have hSplit : -(N n d * Q / 12) ≤ -(Q / (32 * d)) * n + -(N n d * (Q / 32)) := by
    have hEq : Q / (32 * d) * n = N n d * Q / 32 := by unfold N; ring
    rw [neg_mul, hEq]
    linarith only [mul_nonneg hN.le hQ.le]
  refine (mul_le_mul_of_nonneg_left (exp_le_exp.mpr hSplit) (by positivity)).trans ?_
  rw [exp_add, ← mul_assoc]
  have hPoly : (n : ℝ) * d + 1 ≤ ((n : ℝ) * d + 1) ^ 4 := by
    simpa only [pow_one] using pow_le_pow_right₀
      (le_add_of_nonneg_left (by positivity : 0 ≤ (n : ℝ) * d) : 1 ≤ (n : ℝ) * d + 1)
      (by decide : 1 ≤ 4)
  exact mul_le_of_le_one_left (exp_nonneg _)
    ((mul_le_mul_of_nonneg_right hPoly (exp_nonneg _)).trans hp)

/-- From a mesh bound, the loss proportional to the number of insertions
uses the actual terminal layer j, while the tail budget uses the allowed
maximum layer width. -/
theorem mesh_transfer_at_layer {G : Graph n} {S : State G} {b : ℝ} {j : ℕ}
    (hd : 0 < d) (hr : Ready n d ε η) (hs : δ ≤ s) (hδ : 0 ≤ δ)
    (hm : S.val.card = ⌊(s - δ) * N n d⌋₊)
    (hε : 0 ≤ ε) (hη : 0 ≤ η) (hη' : 6 * η ≤ 1 / 2)
    (hA : A ≤ 1) (hloss : 12 * A * η + ε ≤ loss) (hu : 0 ≤ upper)
    (hmesh : MeshLayers G S σ d β A η upper loss)
    (hb : 0 ≤ b) (hb' : b ≤ β) (hj : (j : ℝ) ≤ A * N n d) :
    0 < W G S σ j (exp b) ∧
      |Real.log (W G S σ j (exp b)) / N n d -
          layerProfile d s (if σ then 1 else 0) (j / N n d) b| ≤
        upper + 12 * (j / N n d) * η + 3 * ε + δ + (2 + 2 * s) / d := by
  have hn := hr.1
  letI : NeZero n := ⟨hn.ne'⟩
  have hN : 0 < N n d := by unfold N; positivity
  have hj' := hj.trans (mul_le_of_le_one_left hN.le hA)
  obtain ⟨h1, h2, h3, h4, h5⟩ := small_errors hd hr hj'
  obtain ⟨hCard, hDiff⟩ := rounded_anchor hN hs hδ h1 hm
  obtain ⟨x, hx, hbx⟩ := mesh_cover hd hb hb'
  obtain ⟨hup, hbad⟩ := hmesh x hx j hj
  have ht : (S.val.card : ℝ) / (8 * (N n d) ^ 2) ≤ η := by
    have hh := Finset.card_le_univ S.val
    rw [Fintype.card_fin] at hh
    exact (div_le_div_of_nonneg_right (Nat.cast_le.mpr hh) (by positivity)).trans h5
  have hc := mul_le_mul_of_nonneg_right hj hη
  have hmargin : 2 * (j : ℝ) ≤ exp (N n d * loss - 2 * j * (6 * η)) :=
    h4.trans (exp_le_exp.mpr (by nlinarith only [hc, mul_le_mul_of_nonneg_left hloss hN.le]))
  obtain ⟨hw, hh⟩ := log_sandwich G S σ (s := s) hn hd ht hη hη' hmargin hbad hup
  have hy : 12 * j * η + Real.log 2 ≤ N n d * upper + 12 * j * η + N n d * ε :=
    by linarith only [h3, mul_nonneg hN.le hu]
  have hh' := hh _ hy (by linarith only [mul_nonneg (Nat.cast_nonneg j) hη, mul_nonneg hN.le hε])
  have ha : (j : ℝ) / N n d ≤ 1 := (div_le_one hN).mpr hj'
  have hout :
      |Real.log (W G S σ j (exp x)) / N n d -
        layerProfile d s (if σ then 1 else 0) (j / N n d) x| ≤
          upper + 12 * (j / N n d) * η + 3 * ε + δ := by
    rw [div_sub' hN.ne', abs_div, abs_of_pos hN, div_le_iff₀ hN]
    have hx' := (mul_le_of_le_one_right (abs_nonneg ((S.val.card : ℝ) - N n d * s)) ha).trans hDiff
    have hcancel : ((j : ℝ) / N n d) * N n d = j := div_mul_cancel₀ _ hN.ne'
    nlinarith only [hh', hx', h2, congrArg (· * η) hcancel]
  obtain ⟨hpos, hinterp⟩ := interpolate G S σ d (by linarith only [hs, hδ])
    (by positivity) hN j b x hbx hw hout
  have hCard' : (j : ℝ) + S.val.card ≤ (1 + s) * N n d := by linarith only [hCard, hj']
  have hBound : ((j : ℝ) + S.val.card) / N n d + (j / N n d + s) ≤ 2 + 2 * s := by
    linarith only [(div_le_iff₀ hN).mpr hCard', ha]
  rw [mul_one_div] at hinterp
  exact ⟨hpos, hinterp.trans
    (add_le_add_left (div_le_div_of_nonneg_right hBound (Nat.cast_nonneg d)) _)⟩

end
end HC_RRG.Insertion

#print axioms HC_RRG.Insertion.upper_whp_rounded
#print axioms HC_RRG.Insertion.lower_whp_rounded
#print axioms HC_RRG.Insertion.insertion_fiber_window
#print axioms HC_RRG.Insertion.mesh_transfer_at_layer
