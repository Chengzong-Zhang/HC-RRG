import Transition.RelaxedMeshParts
import Transition.RelaxedUpperGrid
import Transition.RelaxedUpperGraph
import Transition.LayerReference
namespace Transition.Relaxed
open Real Filter Finset P8Hardcore
noncomputable section
open Classical
variable {n d m j : ℕ} {s δ a E : ℝ}

theorem layer_nonneg (σ : Bool) (m j : ℕ) {w : ℝ} (hw : 0 ≤ w)
    (p : Transition.Pairing n d) : 0 ≤ pairingLayerMass σ m j w p := by
  refine sum_nonneg fun X _ => ?_
  unfold layerTerm
  split <;> positivity

set_option maxHeartbeats 800000 in
theorem upper_simple (σ : Bool) (p : SimpleFunctionPairing n d)
    (S : State (graphOfPairing p).val) (hm : S.val.card = m) {w : ℝ} (hw : 0 ≤ w) :
    H (graphOfPairing p).val S.val σ j w ≤ pairingLayerMass σ m j w p.val := by
  refine pair_sum_bound p S σ hm
    (fun B => (1+w)^(freeSites (graphOfPairing p).val S.val B).card)
    (fun X => layerTerm X.1 X.2 σ w p.val) ?_ ?_
  · intro X
    dsimp only [layerTerm]
    split <;> positivity
  · intro B _ _ hn hi
    simp only [layerTerm,if_pos (And.intro hn hi),remaining_simple,le_refl]

def upper_fail (σ : Bool) (s δ E : ℝ) (n d : ℕ) (b : ℝ) (j : ℕ)
    (p : Transition.Pairing n d) :=
  let m := ⌊(s-δ)*N n d⌋₊
  exp (N n d * E) * refAt n d m j σ (b-j/N n d) ≤ pairingLayerMass σ m j (exp b) p

theorem upper_markov (σ : Bool) (b : ℝ) (j : ℕ)
    (hd : 0 < d) (hL : 100000000 ≤ L d) (hs : Scale d s)
    (hδ : 0 < δ) (hE : 2*δ*(1+L d) ≤ E-a)
    (hr : Ready n d δ δ) (he : Even (n*d)) :
    uniformFunctionPairingProb n d (upper_fail σ s δ E n d b j) ≤
    ((n:ℝ)*d+1)^4 * exp (-(N n d*a)) := by
  let m := ⌊(s-δ)*N n d⌋₊
  have hn := hr.1
  have hp : 0 < N n d := by unfold N; positivity
  have hn' : 1 ≤ N n d*δ := by
    have h := hr.2.1
    linarith [Real.log_nonneg (show 1 ≤ (n:ℝ) by exact_mod_cast hn)]
  have hrate := (anchor_rate hd hL hs hp hδ.le hn' (m:=m) rfl).trans hE
  have hh := layer_reference_expectation σ m j (a:=b-j/N n d) hn hd he hs
  rw [sub_add_cancel] at hh
  refine pair_markov (pairingLayerMass σ m j (exp b)) (layer_nonneg σ m j (exp_nonneg b))
    (refAt_pos (d:=d) (m:=m) (j:=j) hn σ (b-j/N n d)) (hh.trans ?_)
  rw [mul_assoc (N n d)]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (exp_le_exp.mpr
    (mul_le_mul_of_nonneg_left hrate hp.le)) (by positivity)) (refAt_pos hn σ _).le

theorem upper_whp (σ : Bool) (β : ℝ) (hd : 0 < d) (hL : 100000000 ≤ L d)
    (hs : Scale d s) (hδ : 0 < δ) (ha : 0 < a) (hE : 2*δ*(1+L d) ≤ E-a) :
    WithHighProbabilityDegree d fun _ G => UpperLayers G σ d s δ β E := by
  apply mesh_whp hd ha β _ (fun n b j _ => upper_fail σ s δ E n d b j)
  · intro n p hf
    unfold UpperLayers at hf
    push_neg at hf
    obtain ⟨S,hS,b,hb,j,hj,h⟩ := hf
    refine ⟨b,hb,j,mem_range.mpr (by omega),0,mem_range.mpr (by omega),?_⟩
    unfold upper_fail
    dsimp only
    rw [refAt_eq S.val hS]
    exact h.le.trans (upper_simple σ p S hS (exp_nonneg _))
  · filter_upwards [ready_eventually hd hδ hδ] with n hn he b _ j _ i _
    exact upper_markov σ b j hd hL hs hδ hE hn he
theorem mesh_upper_proved : UpperMeshEstimates :=
  fun _ _ _ _ _ σ β hd hL hs hδ ha hE => upper_whp σ β hd hL hs hδ ha hE

theorem coarse_upper_proved : CoarseUpper := coarse_upper_of_estimates mesh_upper_proved
theorem fine_upper_proved : FineUpper := fine_upper_of_estimates mesh_upper_proved

theorem bounds_of_insertions (hc : CoarseLower) (hf : FineLower) (ha : SharpIndependence) :
    Profile41 ∧ ShortLayers ∧ Theorem51 ∧ Corollary53 ∧ BoundedStrips :=
  bounds_of_mesh (coarse_mesh_of_parts coarse_upper_proved hc)
    (fine_mesh_of_parts fine_upper_proved hf) ha
end
end Transition.Relaxed
