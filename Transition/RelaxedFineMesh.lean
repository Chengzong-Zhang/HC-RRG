import Transition.Windows
import Transition.RelaxedCoarseMesh
import Transition.RelaxedOutcomes
namespace Transition.Relaxed
open Real Filter P8Hardcore
noncomputable section
open Classical
variable {n d : ℕ} {s A B R : ℝ}

def ShortMesh : Prop := ∃ A B R : ℝ, 0 < A ∧ 0 < B ∧ 60*B+1 ≤ R ∧
  ∀ᶠ d : ℕ in atTop, WithHighProbabilityDegree d fun n G =>
    ∀ s, Scale d s → ∀ β, ∀ σ : Bool, (if σ then Turn d s β else RelaxTurn d s β) →
    ∀ S : State G, S.val.card = anchorSize n d s σ →
      MeshLayers G S σ d (β + power d (-0.1)) (5/L d)
        (B*L d*zeta d) (A*zeta d) (R*zeta d)

theorem short_eta (hB : 0 < B) : ∀ᶠ d : ℕ in atTop, 6*(B*L d*zeta d) ≤ 1/2 := by
  filter_upwards [large_degree,
    (log_times_power (a:=0.5) (by norm_num)).eventually
      (gt_mem_nhds (by positivity : 0 < 1/(12*B)))]
    with d hd hh
  have hL : 1 ≤ L d := by linarith [hd.2]
  have hd' : 0 < (d:ℝ) := Nat.cast_pos.mpr hd.1
  have hz : zeta d ≤ power d (-0.5) :=
    Real.rpow_le_rpow_of_nonpos hd' (le_mul_of_one_le_right hd'.le hL) (by norm_num)
  linarith [(lt_div_iff₀ (by positivity : 0 < 12*B)).mp hh,
    mul_le_mul_of_nonneg_left hz (mul_nonneg hB.le (by linarith : 0 ≤ L d))]

theorem whp_and {A B : (n : ℕ) → Graph n → Prop} (ha : WithHighProbabilityDegree d A)
    (hb : WithHighProbabilityDegree d B) :
    WithHighProbabilityDegree d fun n G => A n G ∧ B n G :=
  whp_pair ha hb (fun _ _ _ h k => ⟨h,k⟩)

theorem short_anchor_profiles_of_mesh (h : ShortMesh) : ShortAnchorProfiles := by
  obtain ⟨A,B,R,hA,hB,hR,hm⟩ := h
  refine ⟨A+60*B+5,by positivity,?_⟩
  filter_upwards [hm,large_degree,short_eta hB,
    budget_eventually (by norm_num : (0:ℝ)<6)] with d he hd hη hb
  have hl : 0 < L d := by linarith [hd.2]
  have hd' := hd.1
  have hz : 0 < zeta d := by unfold zeta; positivity
  have hZ : zeta d / L d ≤ zeta d := div_le_self hz.le (by linarith [hd.2])
  have hδ := (fine_order hd.1 hd.2).trans hZ
  have hJ : 5/L d ≤ 1 := (div_le_one hl).mpr (by linarith [hd.2])
  have hcost : 12*(5/L d)*(B*L d*zeta d)+zeta d = (60*B+1)*zeta d := by
    field_simp
    ring
  have hρ := hcost.le.trans (mul_le_mul_of_nonneg_right hR hz.le)
  have hY : 12*(5/L d)*(B*L d*zeta d)+zeta d ≤ (A+60*B+1)*zeta d :=
    hcost.le.trans (mul_le_mul_of_nonneg_right (by linarith) hz.le)
  have hE : A*zeta d ≤ (A+60*B+1)*zeta d := mul_le_mul_of_nonneg_right (by linarith) hz.le
  obtain ⟨m,hm⟩ := eventually_atTop.mp
    (ready_eventually hd.1 hz (by positivity : 0 < B*L d*zeta d))
  refine whp_upgrade he ?_
  filter_upwards [eventually_ge_atTop m] with n hn G hg s hs β
  have hσ (σ : Bool) (ht : if σ then Turn d s β else RelaxTurn d s β) :
      shortAnchorProfile G d s σ β (A+60*B+5) := by
    intro S hS b h0 hβ j hj
    have hc : (if σ then power d (-(2/3)) else zeta d/L d) ≤ zeta d := by
      split
      · exact hδ
      · exact hZ
    have hh := mesh_transfer hd.1 hs.1.le (hm n hn) (δ:=if σ then power d (-(2/3)) else zeta d/L d) hS
      (by split <;> simp only [power,zeta] <;> positivity) hc (by positivity) hη hJ hρ hY hE
      ((mesh_error hd.1 hd.2 hs hb).trans hδ)
      (hg s hs β σ ht S hS) h0 hβ (hj.trans_eq (by ring))
    exact ⟨hh.1,hh.2.trans_eq (by ring)⟩
  exact ⟨hσ true,hσ false⟩

theorem short_layers_of_anchors (h : ShortAnchorProfiles) (hf : FineAnchors) : ShortLayers := by
  obtain ⟨C,hC,h⟩ := h
  refine ⟨C,hC,?_⟩
  filter_upwards [h,hf] with d hd ha
  refine whp_pair hd ha ?_
  intro n _ G hp hA s hs β
  exact ⟨fun ht => ⟨(hA s hs).2 true,(hp s hs β).1 ht⟩,
    fun ht => ⟨(hA s hs).2 false,(hp s hs β).2 ht⟩⟩

theorem short_mesh_transfer (h : ShortMesh) (hf : FineAnchors) : ShortLayers :=
  short_layers_of_anchors (short_anchor_profiles_of_mesh h) hf

theorem bounds_of_mesh (h : CoarseMesh) (h' : ShortMesh) (ha : SharpIndependence) :
    Profile41 ∧ ShortLayers ∧ Theorem51 ∧ Corollary53 ∧ BoundedStrips := by
  have hc := coarse_mesh_transfer h
  have hs := short_mesh_transfer h' (anchors_of_sharp ha)
  exact ⟨hc,hs,turning_of_layers hs hc⟩
end
end Transition.Relaxed
