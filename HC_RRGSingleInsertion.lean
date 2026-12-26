import HC_RRGInsertionMesh
import Transition.FixedActivitySemantic

namespace HC_RRG.Insertion

open Classical Filter Real P8Hardcore Transition Transition.Relaxed

noncomputable section

def insertionTolerance (K : ℝ) (d : ℕ) (s deficit A bMax : ℝ) : ℝ :=
  let V := varianceScale s bMax
  K * ((L d) ^ 2 / d + Real.sqrt (exteriorCountRate d A / d) +
    Real.sqrt (V * deficit / d) + A * V / d)

private theorem insertion_budgets {d : ℕ} (hd : 0 < d) (hL : 1 ≤ L d)
    {s δ A β : ℝ} (hδ : 0 ≤ δ) (hA : 0 < A) (hcap : A ≤ 0.09) :
    let η := insertionTolerance 1024 d s (L d * δ) A β
    let Q := (d : ℝ) * η ^ 2 / varianceScale s β
    0 < η ∧ 1000 * (L d) ^ 2 / d ≤ η ∧
      32 * exteriorCountRate d A ≤ (d : ℝ) * η ^ 2 ∧
      (1024 : ℝ) ^ 2 * (L d * δ) ≤ Q ∧ 1024 * A * η ≤ Q := by
  let V := varianceScale s β
  let T := exteriorCountRate d A
  let η := insertionTolerance 1024 d s (L d * δ) A β
  let Q := (d : ℝ) * η ^ 2 / V
  change 0 < η ∧ _ ∧ _ ∧ _ ∧ _
  have hd₀ : 0 < (d : ℝ) := by positivity
  have hd₁ : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hL₀ : 0 < L d := by linarith
  have hV : 0 < V := exp_pos _
  have hT : 0 ≤ T := by
    unfold T exteriorCountRate
    have hr : 1 ≤ (d : ℝ) / A := (le_div_iff₀ hA).mpr (by linarith)
    exact mul_nonneg hA.le (by linarith only [Real.log_nonneg hr])
  have hT' : 0 ≤ T / d := div_nonneg hT hd₀.le
  have hDef : 0 ≤ V * (L d * δ) / d := by positivity
  have hA' : 0 < A * V / d := by positivity
  have hL' : 0 < (L d) ^ 2 / d := by positivity
  have hSum : η = 1024 * ((L d) ^ 2 / d + Real.sqrt (T / d) +
      Real.sqrt (V * (L d * δ) / d) + A * V / d) := rfl
  have hη : 0 < η := by
    rw [hSum]
    linarith only [hL', hA', Real.sqrt_nonneg (T / d), Real.sqrt_nonneg (V * (L d * δ) / d)]
  have hBase : 1000 * (L d) ^ 2 / d ≤ η := by
    rw [hSum]
    linarith only [hL', hA', Real.sqrt_nonneg (T / d), Real.sqrt_nonneg (V * (L d * δ) / d),
      show 1000 * (L d) ^ 2 / (d : ℝ) = 1000 * ((L d) ^ 2 / d) by ring]
  have h1 : 1024 * Real.sqrt (T / d) ≤ η := by
    rw [hSum]
    linarith only [hL', hA', Real.sqrt_nonneg (V * (L d * δ) / d)]
  have h2 : 1024 * Real.sqrt (V * (L d * δ) / d) ≤ η := by
    rw [hSum]
    linarith only [hL', hA', Real.sqrt_nonneg (T / d)]
  have h3 : 1024 * (A * V / d) ≤ η := by
    rw [hSum]
    linarith only [hL', Real.sqrt_nonneg (T / d), Real.sqrt_nonneg (V * (L d * δ) / d)]
  refine ⟨hη, hBase, ?_, ?_, ?_⟩
  · have hsq := pow_le_pow_left₀ (by positivity : 0 ≤ 1024 * Real.sqrt (T / d)) h1 2
    rw [mul_pow, Real.sq_sqrt hT'] at hsq
    have hp := mul_le_mul_of_nonneg_left hsq hd₀.le
    rw [show (d : ℝ) * (1024 ^ 2 * (T / d)) = 1024 ^ 2 * T by field_simp] at hp
    change 32 * T ≤ _
    linarith only [hp, hT]
  · change _ ≤ Q
    unfold Q
    apply (le_div_iff₀ hV).mpr
    have hsq := pow_le_pow_left₀ (by positivity : 0 ≤ 1024 * Real.sqrt (V * (L d * δ) / d)) h2 2
    rw [mul_pow, Real.sq_sqrt hDef] at hsq
    have hp := mul_le_mul_of_nonneg_left hsq hd₀.le
    rw [show (d : ℝ) * (1024 ^ 2 * (V * (L d * δ) / d)) =
      1024 ^ 2 * (L d * δ) * V by field_simp; ring] at hp
    exact hp
  · change _ ≤ Q
    unfold Q
    apply (le_div_iff₀ hV).mpr
    have hp := (div_le_iff₀ hd₀).mp (show 1024 * A * V / d ≤ η by
      simpa only [mul_div_assoc, mul_assoc] using h3)
    nlinarith only [mul_le_mul_of_nonneg_right hp hη.le]

/-- Hexagon Proposition B.3. The high probability event is simultaneous
over every independent anchor of the given size, both exterior graphs,
all terminal layers, and the full activity interval. -/
theorem singleInsertion :
    ∃ K C : ℝ, 0 < K ∧ 0 < C ∧ ∀ᶠ d : ℕ in atTop,
      ∀ s : ℝ, Scale d s → ∀ y A bMax : ℝ,
        0 < y → y ≤ s → 0 < A → A ≤ 0.09 → 0 ≤ bMax → bMax ≤ Real.log 1.05 →
        let η := insertionTolerance K d s (L d * (s - y)) A bMax
        η ≤ 0.01 →
        Native11.graphEvent d (fun n G =>
          ∀ (S : State G), S.val.card = ⌊y * N n d⌋₊ →
            ∀ (σ : Bool) (j : ℕ), (j : ℝ) ≤ A * N n d →
              ∀ b : ℝ, 0 ≤ b → b ≤ bMax →
                0 < W G S σ j (exp b) ∧
                  |Real.log (W G S σ j (exp b)) / N n d -
                    layerProfile d s (if σ then 1 else 0) (j / N n d) b| ≤
                    C * (L d * (s - y) + (j / N n d) * η + L d / d)) := by
  refine ⟨1024, 32, by norm_num, by norm_num, ?_⟩
  filter_upwards [large_degree, insertion_degree_budget] with d hd hdeg s hs y A β hy hys hA hcap hβ hβ' η₀ hη'
  let δ := s - y
  let η := insertionTolerance 1024 d s (L d * δ) A β
  let Q := (d : ℝ) * η ^ 2 / varianceScale s β
  let τ := L d / d
  let ε := min (1 / (d : ℝ)) (Q / (256 * (1 + L d)))
  let upper := (δ + ε) * (1 + L d) + τ
  change η ≤ 0.01 at hη'
  have hd₀ : 0 < (d : ℝ) := by exact_mod_cast hd.1
  have hδ : 0 ≤ δ := sub_nonneg.mpr hys
  have hδs : δ ≤ s := sub_le_self s hy.le
  have hL : 1 ≤ L d := hdeg.2.1
  have hL₀ : 0 < L d := by linarith
  have hsL := (scale_sandwich hd.1 hd.2 hs).2.1
  obtain ⟨hη, hBase, hFirst, hDef, hLinear⟩ := insertion_budgets hd.1 hL (s := s) (β := β) hδ hA hcap
  change 0 < η at hη
  change (1024 : ℝ) ^ 2 * (L d * δ) ≤ Q at hDef
  change 1024 * A * η ≤ Q at hLinear
  have hQ : 0 < Q := by unfold Q varianceScale; positivity
  have hτ : 0 < τ := by unfold τ; positivity
  have hε : 0 < ε := by unfold ε; positivity
  have hε₁ : ε ≤ 1 / (d : ℝ) := min_le_left _ _
  have hε₂ : ε * (1 + L d) ≤ Q / 256 := by
    calc
      _ ≤ (Q / (256 * (1 + L d))) * (1 + L d) :=
        mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)
      _ = Q / 256 := by field_simp [show 1 + L d ≠ 0 by positivity]; ring
  have hε₃ : ε ≤ Q / 256 := by
    exact (le_mul_of_one_le_right hε.le (by linarith)).trans hε₂
  have hδ₂ : δ * (1 + L d) ≤ Q / 256 := by
    have hDef' : L d * δ ≤ Q / 1048576 := by
      apply (le_div_iff₀ (by norm_num : (0 : ℝ) < 1048576)).mpr
      simpa only [mul_comm (L d * δ), show (1024 : ℝ) ^ 2 = 1048576 by norm_num] using hDef
    calc
      _ = δ + L d * δ := by ring
      _ ≤ 2 * (L d * δ) := by
        linarith only [mul_le_mul_of_nonneg_right hL hδ, one_mul δ]
      _ ≤ Q / 256 := by linarith only [hDef', hQ.le]
  have hUL : ∀ σ : Bool, WithHighProbabilityDegree d
      fun n G => ∀ S : State G, S.val.card = ⌊(s - δ) * N n d⌋₊ →
        MeshLayers G S σ d β A η upper (Q / 64) := by
    intro σ
    have hU := upper_whp_rounded (σ := σ) (β := β) hd.1 hd.2 hs hδ hδs hε hτ
      (upper := upper) (by unfold upper; linarith)
    have hF := insertion_fiber_window (σ := σ) hdeg.1 hL hdeg.2.2.1 hs.1.le hsL
      hδ hδs hcap hβ hβ' hη hBase hη'
    have hE : (δ + ε) * (1 + L d) + Q / 64 + Q / 128 ≤ Q / 32 := by
      rw [add_mul]
      linarith only [hε₂, hδ₂]
    have hLower := lower_whp_rounded hdeg.1 hd.2 hs hδ hδs hε hη
      (hη'.trans (by norm_num)) hA hcap hFirst (show 0 < Q / 128 by positivity) hE hF
    exact whp_pair hU hLower (fun _ _ _ a b => merge_mesh hd.1 (by linarith only [hcap]) a b)
  apply Native11.graphEvent_of
  apply whp_upgrade (whp_pair (hUL true) (hUL false) (fun _ _ _ ht hf => And.intro ht hf))
  filter_upwards [ready_eventually hd.1 hε hη] with n hr G hMesh S hS σ j hj b hb hb'
  have hLoss : 12 * A * η + ε ≤ Q / 64 := by linarith only [hLinear, hε₃]
  have hUpper : 0 ≤ upper := by unfold upper; positivity
  have hS' : S.val.card = ⌊(s - δ) * N n d⌋₊ := by simpa only [δ, sub_sub_cancel] using hS
  have hMesh' : MeshLayers G S σ d β A η upper (Q / 64) := by
    cases σ
    · exact hMesh.2 S hS'
    · exact hMesh.1 S hS'
  obtain ⟨hp, hBound⟩ := mesh_transfer_at_layer hd.1 hr hδs hδ hS' hε.le hη.le
    (by linarith only [hη']) (by linarith only [hcap]) hLoss hUpper hMesh' hb hb' hj
  refine ⟨hp, hBound.trans ?_⟩
  have hετ : ε ≤ τ := hε₁.trans (div_le_div_of_nonneg_right hL (Nat.cast_nonneg d))
  have hεScale : ε * (1 + L d) ≤ 2 * τ := by
    have hmul := mul_le_mul_of_nonneg_right hε₁ (show 0 ≤ 1 + L d by positivity)
    unfold τ
    have h := div_le_div_of_nonneg_right (show 1 + L d ≤ 2 * L d by linarith only [hL])
      (Nat.cast_nonneg d)
    linarith only [hmul, h, show 1 / (d : ℝ) * (1 + L d) = (1 + L d) / d by ring,
      show 2 * L d / (d : ℝ) = 2 * (L d / d) by ring]
  have hdiv : (2 + 2 * s) / (d : ℝ) ≤ 6 * τ := by
    unfold τ
    have h := div_le_div_of_nonneg_right (show 2 + 2 * s ≤ 6 * L d by linarith only [hsL, hL])
      (Nat.cast_nonneg d)
    linarith only [h, show 6 * L d / (d : ℝ) = 6 * (L d / d) by ring]
  have hD : δ ≤ L d * δ := by simpa only [one_mul] using mul_le_mul_of_nonneg_right hL hδ
  have hD' : δ * (1 + L d) ≤ 2 * (L d * δ) := by nlinarith only [hD]
  let layer := (j : ℝ) / N n d * η
  have hAct : 0 ≤ layer := mul_nonneg
    (div_nonneg (Nat.cast_nonneg _) (by unfold N; positivity)) hη.le
  change upper + 12 * ((j : ℝ) / N n d) * η + 3 * ε + δ + (2 + 2 * s) / d ≤
    32 * (L d * δ + ((j : ℝ) / N n d) * η + τ)
  rw [mul_assoc (12 : ℝ)]
  change upper + 12 * layer + 3 * ε + δ + (2 + 2 * s) / d ≤ 32 * (L d * δ + layer + τ)
  unfold upper
  rw [add_mul]
  calc
    _ ≤ (2 * (L d * δ) + 2 * τ + τ) + 12 * layer + 3 * τ + L d * δ + 6 * τ :=
      add_le_add (add_le_add (add_le_add
        (add_le_add_right (add_le_add_right (add_le_add hD' hεScale) τ) (12 * layer))
        (mul_le_mul_of_nonneg_left hετ (by norm_num))) hD) hdiv
    _ = 3 * (L d * δ) + 12 * layer + 12 * τ := by ring
    _ ≤ 32 * (L d * δ) + 32 * layer + 32 * τ :=
      add_le_add (add_le_add (mul_le_mul_of_nonneg_right (by norm_num) (mul_nonneg hL₀.le hδ))
        (mul_le_mul_of_nonneg_right (by norm_num) hAct))
        (mul_le_mul_of_nonneg_right (by norm_num) hτ.le)
    _ = _ := by ring

end
end HC_RRG.Insertion

#print axioms HC_RRG.Insertion.singleInsertion
