import Transition.GeometryVacancyFieldRepair
import Transition.RateAligned
import Transition.RateCoverMean
namespace Transition.Field
noncomputable section
open Real P8Hardcore Finset Classical Filter Vacancy
variable {C l β : ℝ} {n d : ℕ} {G : Graph n} {H : Finset (Fin n)} {p : Fin n → ℝ}

open Band MeasureTheory
open scoped Topology
variable {q : ℝ} {V : Type} {N : V → Fin d → V} {v : V}

def starError (l : ℝ) (x : Star d) := |z l x.1-∑ j, phi x.1 (x.2 j)|

def starSound (l : ℝ) (x : Star d) :=
  0 < x.1 ∧ (∀ j, x.1+x.2 j < 0.9) ∧ starError l x ≤ 1

def starPair (l q : ℝ) (x : Star d) : ℝ × ℝ :=
  if starSound l x then (starError l x,x.1) else (1,q)

theorem star_range (a : Anchor d l q) {x : Star d} (hx : StarUnit x) :
    starPair l q x ∈ Set.Icc (0:ℝ × ℝ) 1 := by
  unfold starPair
  split
  next h => exact ⟨⟨abs_nonneg _,hx.1.1⟩,⟨h.2.2,hx.1.2⟩⟩
  next => exact ⟨⟨zero_le_one,a.ref.1.le⟩,⟨le_rfl,a.ref.2.1.le.trans (by norm_num)⟩⟩

theorem star_converges (a : Anchor d l q) {x : Star d} {u : ℕ → Star d}
    (ht : Tendsto u atTop (𝓝 x)) (h : Aligned l x) :
    Tendsto (fun k => starPair l q (u k)) atTop (𝓝 (0,x.1)) := by
  have e := h.equation a.hl
  have hs : 0 < 1-x.1 := by linarith [e.2.1,a.theta.2]
  have h₁ : Tendsto (fun k => (u k).1) atTop (𝓝 x.1) := (continuous_fst.tendsto x).comp ht
  have h₂ (j : Fin d) : Tendsto (fun k => (u k).2 j) atTop (𝓝 (x.2 j)) :=
    tendsto_pi_nhds.mp ((continuous_snd.tendsto x).comp ht) j
  have h₃ (j : Fin d) : x.1+x.2 j < 0.9 := by
    have hu := (h.2.2.1 j).2.trans (mul_le_mul_of_nonneg_right a.theta.2 hs.le)
    linarith only [hu,e.2.1,a.theta.2]
  have hz : Tendsto (fun k => z l (u k).1) atTop (𝓝 (z l x.1)) :=
    (((h₁.const_sub 1).const_mul l).div h₁ e.1.ne').log (div_pos (mul_pos a.hl hs) e.1).ne'
  have hp (j : Fin d) : Tendsto (fun k => phi (u k).1 ((u k).2 j)) atTop
      (𝓝 (phi x.1 (x.2 j))) := by
    have h₀ : 0 < 1-x.2 j/(1-x.1) := sub_pos.mpr ((div_lt_one hs).mpr (by linarith [h₃ j]))
    exact ((((h₂ j).div (h₁.const_sub 1) hs.ne').const_sub 1).log h₀.ne').neg
  have he : Tendsto (fun k => starError l (u k)) atTop (𝓝 0) := by
    have hv := (hz.sub (tendsto_finset_sum univ (fun j _ => hp j))).abs
    rw [e.2.2.2,sub_self,abs_zero] at hv
    exact hv
  have hh : ∀ᶠ k in atTop, ∀ j, (u k).1+(u k).2 j < 0.9 :=
    eventually_all.mpr fun j => (h₁.add (h₂ j)).eventually (gt_mem_nhds (h₃ j))
  apply (he.prodMk_nhds h₁).congr'
  filter_upwards [h₁.eventually (lt_mem_nhds e.1),hh,he.eventually (gt_mem_nhds zero_lt_one)]
    with k hk h' hk'
  exact (if_pos (show starSound l (u k) from ⟨hk,h',le_of_lt hk'⟩)).symm

end
end Transition.Field
#print axioms Transition.Field.star_converges

