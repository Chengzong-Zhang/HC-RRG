import Transition.SmallActivityBridgeWhp
import Transition.SmallActivityBridgeCompactMarkov
import Transition.SmallActivityEulerExclusion
import Transition.SmallActivityWindow

namespace Transition.Bridge

open Classical Filter P8Hardcore
open scoped Topology
noncomputable section
set_option maxHeartbeats 1200000

/-- The activity interval used for the finite-graph coercivity and entropy estimates. -/
def FastFamily (d : ℕ) (b₁ : ℝ) : Family :=
  fun _ _ z => Table.Window d 0.24 b₁ z

theorem fastFamily_pos {d m : ℕ} (hd : 0 < d) {J : Graph m} {b₁ z : ℝ}
    (hz : FastFamily d b₁ m J z) : 0 < z ∧ z ≤ 1.05 := by
  have h : 0 < (d : ℝ) := Nat.cast_pos.mpr hd
  exact ⟨(by positivity : 0 < 1 / (2 * (d : ℝ))).trans_le hz.1, hz.2.1⟩

/-- The sequence assertion used here is §14.1 restricted to the fast interval.
The graph test may depend on the fixed degree and the threshold. -/
def FastCompact : Prop :=
  ∀ᶠ d : ℕ in atTop, ∀ s b₁, Scale d s → Turn d s b₁ →
    ∃ B, WithHighProbabilityDegree d B ∧ RegularCompact d (FastFamily d b₁) B

/-- The uniform conclusion of §14.2 on the finite regular host. -/
def FastCoercivity : Prop :=
  ∀ᶠ d : ℕ in atTop, ∃ c : ℝ, 0 < c ∧
    WithHighProbabilityDegree d (fun m J => ∀ s b₁, Scale d s → Turn d s b₁ →
      UniformK (FastFamily d b₁) c m J ∧
      ∀ z, FastFamily d b₁ m J z → c / ((1 + 1.05) * m) ≤ gap J z)

theorem fastCoercivity_of_compact (h : FastCompact) : FastCoercivity := by
  filter_upwards [h, thresholds_proved, eventually_ge_atTop (1 : ℕ)] with d hd ht hd'
  obtain ⟨s, hs, hs_unique⟩ := ht.1
  obtain ⟨b₁, hb₁, hb_unique⟩ := ht.2 s hs
  obtain ⟨B, hB, hcompact⟩ := hd s b₁ hs hb₁
  obtain ⟨c, hc, hG⟩ := gapfull_whp_of_compact (Nat.succ_le_iff.mp hd') (FastFamily d b₁)
    (fun _ _ _ hz => fastFamily_pos (Nat.succ_le_iff.mp hd') hz) hB hcompact
  refine ⟨c, hc, fun ε hε => ?_⟩
  obtain ⟨M, hM⟩ := hG ε hε
  refine ⟨M, fun n hn he hdn => (hM n hn he hdn).trans (prob_mono ?_)⟩
  intro J hJ s' b' hs' hb'
  have hs_eq := hs_unique s' hs'
  subst s'
  have hb_eq := hb_unique b' hb'
  subst b'
  exact hJ

theorem fast_lsi_fixed {d : ℕ} (hd : 3 ≤ d) {b₁ : ℝ} {B : ∀ m, Graph m → Prop}
    (hB : WithHighProbabilityDegree d B) (hc : RegularCompact d (FastFamily d b₁) B) :
    ∃ C : ℝ, 0 < C ∧ WithHighProbabilityDegree d (fun n G =>
      ∀ z, FastFamily d b₁ n G z → ∀ f,
        entropySq G z f ≤ C * birthEnergy G (fun _ => z) f) := by
  have hd' : 0 < d := by omega
  let A := FastFamily d b₁
  obtain ⟨c, hc', hK⟩ := uniform_K_of_compact hd' A
    (fun _ _ _ hz => fastFamily_pos hd' hz) hB hc
  let E : ∀ n, Graph n → Prop := fun n J => B n J ∧ UniformK A c n J
  have hE : WithHighProbabilityDegree d E := Relaxed.whp_and hB hK
  refine Relative.uniform_lsi_of_euler_exclusion hd' A (E := E)
    (fun _ _ _ hz => ⟨hz.1, hz.2.1⟩) hc' hE ?_ ?_
  · intro n J z hJ hz f
    change c * variance (hardCore J (fun _ => z)) f ≤ birthEnergy J (fun _ => z) f
    have hpos : 0 < z := (fastFamily_pos hd' hz).1
    have hk : UniformK A c n J := hJ.2
    have hscalar := scalar_of_K J (fun _ => z) (fun _ => hpos) hc' (hk z hz) f
    have hbridge {i j : Fintype (State J)}
        (h : c * @variance _ i (hardCore J (fun _ => z)) f ≤ birthEnergy J (fun _ => z) f) :
        c * @variance _ j (hardCore J (fun _ => z)) f ≤ birthEnergy J (fun _ => z) f := by
      rw [Subsingleton.elim j i]
      exact h
    exact hbridge hscalar
  intro n G z α f t hn hreg hh hb hdata hα
  obtain ⟨M, hM⟩ := eventually_atTop.mp ((hn.eventually (eventually_gt_atTop 0)).and hdata)
  let step := fun i : ℕ => M + i
  have hstep : Tendsto step atTop atTop := by
    apply tendsto_atTop_mono (fun i => ?_) tendsto_id
    dsimp [step]
    omega
  have htail (i : ℕ) := (hM (step i) (Nat.le_add_right M i)).2
  have hpositive (i : ℕ) := (hM (step i) (Nat.le_add_right M i)).1
  have hcuts := hc (n ∘ step) (fun i => G (step i)) (z ∘ step)
    hpositive (hn.comp hstep) (fun i => hreg (step i))
    (Eventually.of_forall fun i => (htail i).1.1)
    (fun r η hη => by
      obtain ⟨ρ, hρ, hρ'⟩ := hh r η hη
      exact ⟨ρ, hρ, hstep.eventually hρ'⟩)
    (fun r => (hb r).comp hstep) (fun i => (htail i).2.1)
  exact Closing.exclude_of_compact hd (hn.comp hstep) (hα.comp hstep)
    (fun r η hη => by
      obtain ⟨ρ, hρ, hρ'⟩ := hh r η hη
      exact ⟨ρ, hρ, hstep.eventually hρ'⟩)
    hcuts.finite (Eventually.of_forall fun i => (htail i).2.2)

theorem windowLSI_of_compact (h : FastCompact) : WindowLSI := by
  filter_upwards [h, thresholds_proved, eventually_ge_atTop (3 : ℕ)] with d hd ht hd'
  obtain ⟨s, hs, hs_unique⟩ := ht.1
  obtain ⟨b₁, hb₁, hb_unique⟩ := ht.2 s hs
  obtain ⟨B, hB, hcompact⟩ := hd s b₁ hs hb₁
  obtain ⟨C, hC, hG⟩ := fast_lsi_fixed hd' hB hcompact
  refine ⟨C, hC, fun ε hε => ?_⟩
  obtain ⟨M, hM⟩ := hG ε hε
  refine ⟨M, fun n hn he hdn => (hM n hn he hdn).trans (prob_mono ?_)⟩
  intro J hJ s' b' hs' hb' b hbin hlo
  have hs_eq := hs_unique s' hs'
  subst s'
  have hb_eq := hb_unique b' hb'
  subst b'
  have hhi : Real.exp b ≤ Real.exp (b₁ - power d (-0.24)) := Real.exp_le_exp.mpr hbin
  have hbnd : b ≤ Real.log 1.05 :=
    (hbin.trans (sub_le_self _ (by unfold power; positivity))).trans hb₁.2.1.le
  have hpos : (0 : ℝ) < 1.05 := by norm_num
  exact hJ _ ⟨hlo, (Real.exp_le_exp.mpr hbnd).trans_eq (Real.exp_log hpos), hhi⟩

theorem theorem12_of_fastCompact (h : FastCompact) : Theorem12 :=
  theorem12_of_window_lsi (windowLSI_of_compact h)

end
end Transition.Bridge

#print axioms Transition.Bridge.fastCoercivity_of_compact
#print axioms Transition.Bridge.theorem12_of_fastCompact
