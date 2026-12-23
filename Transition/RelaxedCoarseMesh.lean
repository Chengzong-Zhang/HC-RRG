import Transition.RelaxedMeshTransfer
import Transition.RelaxedCoarse
namespace Transition.Relaxed
open Real Filter P8Hardcore
noncomputable section
open Classical
variable {n d : ℕ} {s : ℝ}

theorem mesh_error (hd : 0 < d) (hl : 100000000 ≤ L d) (hs : Scale d s)
    (hb : 6*(L d)^2/d ≤ power d (-(2/3))) :
    (2+2*s)*(1/d) ≤ power d (-(2/3)) := by
  obtain ⟨t,ht,_,hu⟩ := scale_exists_bounds hd hl
  rw [scale_unique hd hs ht,mul_one_div]
  exact le_trans (div_le_div_of_nonneg_right (by nlinarith) (Nat.cast_nonneg _)) hb

theorem whp_upgrade {A B : (n : ℕ) → Graph n → Prop} (h : WithHighProbabilityDegree d A)
    (hh : ∀ᶠ n : ℕ in atTop, ∀ G : Graph n, A n G → B n G) :
    WithHighProbabilityDegree d B := by
  intro ε he
  obtain ⟨m,hm⟩ := h ε he
  obtain ⟨k,hk⟩ := eventually_atTop.mp hh
  refine ⟨max m k,fun n hn hp hdn => (hm n ((le_max_left _ _).trans hn) hp hdn).trans ?_⟩
  exact prob_mono (hk n ((le_max_right _ _).trans hn))

def CoarseMesh : Prop := ∀ᶠ d : ℕ in atTop, WithHighProbabilityDegree d fun n G =>
  ∀ s, Scale d s → ∀ (σ : Bool) (S : State G), S.val.card = coarseSize n d s →
    MeshLayers G S σ d (Real.log 1.05) 0.09 (power d (-0.302))
      (2*power d (-0.302)) (power d (-0.15))

theorem coarse_mesh_transfer (h : CoarseMesh) : Profile41 := by
  refine ⟨7,by norm_num,?_⟩
  filter_upwards [large_degree,h,budget_eventually (by norm_num : (0:ℝ)<6),
    (neg_power_limit (by norm_num : (0:ℝ)<0.302)).eventually
      (gt_mem_nhds (by norm_num : (0:ℝ)<1/12)),
    (neg_power_limit (by norm_num : (0:ℝ)<0.152)).eventually
      (gt_mem_nhds (by norm_num : (0:ℝ)<1/3))]
    with d hd hm hb hη hρ
  have hd' : 0 < (d:ℝ) := Nat.cast_pos.mpr hd.1
  have h1 : 1 ≤ (d:ℝ) := by exact_mod_cast hd.1
  have hp : 0 < power d (-0.302) := by unfold power; positivity
  have hr : 12*0.09*power d (-0.302)+power d (-0.302) ≤ power d (-0.15) := by
    have ha : power d (-0.152) * power d (-0.15) = power d (-0.302) := by
      unfold power
      rw [← Real.rpow_add hd']
      norm_num
    have hz := mul_le_mul_of_nonneg_right hρ.le (by unfold power; positivity : 0 ≤ power d (-0.15))
    linarith
  refine whp_upgrade hm ?_
  filter_upwards [ready_eventually hd.1 hp hp] with n hn G hg s hs σ S hS b h0 hβ j hj
  have hi := (mesh_error hd.1 hd.2 hs hb).trans
    (Real.rpow_le_rpow_of_exponent_le h1 (by norm_num : -(2/3:ℝ) ≤ -0.302))
  have hh := mesh_transfer (δ:=power d (-0.33)) (J:=0.09) (E:=2*power d (-0.302)) (Y:=3*power d (-0.302)) hd.1 hs.1.le hn hS
    (by unfold power; positivity) (Real.rpow_le_rpow_of_exponent_le h1 (by norm_num)) hp.le
    (by linarith) (by norm_num) hr (by linarith) (by linarith) hi
    (hg s hs σ S hS) h0 hβ hj
  exact ⟨hh.1,hh.2.trans (by linarith)⟩
end
end Transition.Relaxed
