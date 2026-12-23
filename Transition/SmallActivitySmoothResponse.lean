import Transition.SmallActivitySmoothJump
namespace Transition.Smooth
open P8Hardcore Finset Real Local Green Herbst
noncomputable section
open Classical
set_option maxHeartbeats 900000
variable {n d : ℕ} {a K C θ : ℝ} (G : Graph n) (u : Fin n → ℝ)
open Part
variable {B R J S : Finset (Fin n)} {i : Fin n} {X X' : State G} {k : ℕ}

def Deep (B R J : Finset (Fin n)) (k : ℕ) := sites G B J ⊆ R ∧
  ∀ i ∈ B, i ∉ R → ∀ x ∈ sites G B J, Far G (k+2) i x

def row (k : ℕ) (m : Fin n → Fin n → ℝ) (v : Fin n → ℝ) (z : Fin n) :=
  ∑ x, tail G id k m z x * v x

theorem row_pos {m : Fin n → Fin n → ℝ} (hm : Certified G id m K θ)
    (v : Fin n → ℝ) (hv : ∀ j, 0 ≤ v j) (z : Fin n) : 0 ≤ row G k m v z := by
  refine sum_nonneg fun x _ => mul_nonneg ?_ (hv x)
  unfold tail
  split
  · exact hm.1 _ _
  exact le_rfl

theorem cov_response {m : Fin n → Fin n → ℝ} (hm : Certified G id m K θ)
    {μ : State G → ℝ} (hb : Dominates G μ m) (b : Fin n → ℝ)
    (hf : ∀ x ∈ sites G B J, Far G (k+2) i x) (hs : S ⊆ ball G 2 i) :
    |covAt G μ (vacant G S) (obs G B J b)| ≤
      ∑ z ∈ ball G 2 i, row G k m (inc G B J b) z := by
  let v := inc G B J b
  have hp : ∀ z, 0 ≤ row G k m v z := row_pos G hm v (inc_pos G B J b)
  refine (hb _ _ _ _ (flip_control G _ _ (fun _ _ _ h => vac_flip G S h))
    (flip_control G _ _ (fun _ _ _ h => obs_flip G B J b h))).trans ?_
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg hs (fun z _ _ => hp z))
  unfold bil
  rw [← sum_subset (subset_univ S) (fun z _ hz => by simp [hz])]
  apply le_of_eq
  refine sum_congr rfl fun z hz => sum_congr rfl fun x _ => ?_
  dsimp only
  rw [if_pos hz,one_mul,mul_comm]
  by_cases hx : x ∈ sites G B J
  · obtain ⟨p,hp⟩ := (mem_filter.mp (hs hz)).2
    have hzx : Far G k z x := by
      intro q
      have hh := hf x hx (p.append q)
      rw [SimpleGraph.Walk.length_append] at hh
      omega
    have he : Far G k (id z) (id x) := hzx
    rw [tail,if_pos he]
  have hv : inc G B J b x = 0 := sum_eq_zero fun j hj => if_neg
    (fun h => hx (mem_biUnion.mpr ⟨j,hj,h⟩))
  simp only [v,hv,mul_zero]

theorem response {m : Fin n → Fin n → ℝ} (hm : Certified G id m K θ)
    (hb : Dominates G (piR G u R X) m) (b : Fin n → ℝ)
    (hu : ∀ i, 0 < u i) (hu' : ∀ i, u i ≤ 1.05) (hd : DegreeLE G d)
    (h : Deep G B R J k) (hi : i ∈ B) (hf : Flip G i X X') :
    |step (piR G u R) (obs G B J b) X' - step (piR G u R) (obs G B J b) X| ≤
      costVac d * ∑ z ∈ ball G 2 i, row G k m (inc G B J b) z := by
  by_cases hr : i ∈ R
  · have he : X' ∈ extFiber G R X := (ext_iff G R X X').mpr
      (fun j hj => (hf j (fun he => hj (he ▸ hr))).symm)
    unfold step
    rw [pi_const G u R he,sub_self,abs_zero]
    exact mul_nonneg (by unfold costVac;positivity)
      (sum_nonneg fun z _ => row_pos G hm _ (inc_pos G B J b) z)
  have hs : sites G B J ⊆ R \ Part.N G R i := by
    intro x hx
    refine mem_sdiff.mpr ⟨h.1 hx,fun ha => ?_⟩
    have hh := h.2 i hi hr x hx (.cons (mem_filter.mp ha).2 .nil)
    change k+2 ≤ 1 at hh
    omega
  exact pi_jump G u hu hu' hd hf _ (uses_mono G (obs_uses G B J b) hs) _
    (fun _ _ hs => cov_response G hm hb b (h.2 i hi hr) hs)
end
end Transition.Smooth
#print axioms Transition.Smooth.response