import Transition.RelaxedAnchorColors
namespace Transition.Relaxed
open Finset Real
noncomputable section
open Classical
variable {n d : ℕ}
def jointAnchor (S T : Finset (Fin n)) (p : Transition.Pairing n d) :=
  noInternalPairs S p ∧ noInternalPairs T p

theorem joint_admissible (S T : Finset (Fin n)) (p : Transition.Pairing n d)
    (h : jointAnchor S T p) : layerAdmissible S (S ∩ T) (T \ S) true p := by
  refine ⟨h.1,fun x hx ht => h.2 x (mem_inter.mp hx).2 (mem_sdiff.mp ht).1,?_⟩
  exact fun _ x hx ht => h.2 x (mem_sdiff.mp hx).1 (mem_sdiff.mp ht).1

set_option maxHeartbeats 700000 in
theorem joint_tilted (hn : 0 < n) (hd : 0 < d) (he : Even (n*d))
    (S T : Finset (Fin n)) (hst : T.card = S.card) (hm : 2*S.card < n) :
    let p := (S.card:ℝ)/n
    let t := ((S ∩ T).card:ℝ)/n
    uniformFunctionPairingProb n d (jointAnchor S T) * ((1-p)/(1-2*p))^(2*S.card*d) ≤
      ((n:ℝ)*d+1)^4 * (((1-p)^4+(t-p^2)^2)/(1-2*p)^2)^(n*d/2) := by
  let U := S ∩ T
  let V := T \ S
  let f (x : Stub n d) := layerColor S U V x.1
  let p := (S.card:ℝ)/n
  let t := (U.card:ℝ)/n
  let z := (1-p)/(1-2*p)
  let u (c : Fin 4) := (colorCount f c:ℝ)/Fintype.card (Stub n d)
  have hp : 2*p < 1 := by
    rw [show 2*p = 2*(S.card:ℝ)/n by unfold p; ring,div_lt_one (by positivity)]
    exact_mod_cast hm
  have hz : 0 ≤ z := div_nonneg (by linarith) (by linarith)
  have hv : Disjoint S V := disjoint_left.mpr fun _ h h' => (mem_sdiff.mp h').2 h
  have hu : U ⊆ S := inter_subset_left
  have hk := card_le_card hu
  have hc : Fintype.card (Stub n d) = n*d := by simp
  have h0 : colorCount f 0 = U.card*d := by
    unfold f
    rw [colorCount_stubs,colorCount_eq_card _ _ U (layerColor_mem_T S U V)]
  have h1 : colorCount f 1 = (S.card-U.card)*d := by
    unfold f
    rw [colorCount_stubs,colorCount_eq_card _ _ (S \ U) layerColor_mem_Sdiff,card_sdiff hu]
  have h2 : colorCount f 2 = (S.card-U.card)*d := by
    unfold f
    rw [colorCount_stubs,colorCount_eq_card _ _ V (layerColor_mem_B hu hv)]
    have heq : V = T \ U := by ext; simp [V,U]
    rw [heq,card_sdiff (show U ⊆ T from inter_subset_right),hst]
  have hsum : ∑ c, u c = 1 := by
    simp only [u, ← sum_div, ← Nat.cast_sum, sum_colorCount]
    exact div_self (by rw [hc]; positivity)
  have ha (c : Fin 4) (k : ℕ) (h : colorCount f c = k*d) : u c = (k:ℝ)/n := by
    unfold u
    rw [h,hc,Nat.cast_mul,Nat.cast_mul,mul_div_mul_right _ _ (by positivity)]
  have hsub : ((S.card-U.card:ℕ):ℝ)/n = p-t := by
    rw [Nat.cast_sub hk,sub_div]
  have hmass := anchor_color_mass (t:=t) hp u (ha 0 _ h0)
    ((ha 1 _ h1).trans hsub) ((ha 2 _ h2).trans hsub) hsum
  have hh := tilt_event (pairingEquiv n d) f (allowedLayerPair true)
    (allowedLayerPair_symm true) (by rwa [hc]) (layerAdmissible S U V true)
    (fun q => layer_admissible_color S U V hu hv true q) (anchorTilt z)
    (fun c => by unfold anchorTilt; split_ifs <;> positivity)
  dsimp only at hh hmass ⊢
  rw [anchor_tilt_weight f h0 h1 h2 hk] at hh
  change _ ≤ _ * (∑ c : Fin 4 × Fin 4, if allowedLayerPair true c.1 c.2 then
    u c.1*anchorTilt z c.1*(u c.2*anchorTilt z c.2) else 0)^(Fintype.card (Stub n d)/2) at hh
  rw [hmass,hc,Fintype.card_fin,Nat.cast_mul] at hh
  refine le_trans (mul_le_mul_of_nonneg_right (pairingProb_mono (joint_admissible S T))
    (pow_nonneg hz _)) ?_
  rw [pairingProb_as_mean]
  exact hh
end
end Transition.Relaxed
