import Transition.BarrierLimit
import Transition.BarrierRayleigh
namespace Transition
noncomputable section
open Classical P8Hardcore Real Filter Set MeasureTheory
open scoped Topology

attribute [local instance high] Small.stateFintype

/-- Actual scaled occupation pair of a small-gap eigenfunction, on the
specified graph event. -/
def tinyMode (d : ℕ) (b : ℝ) (good : ∀ n, Graph n → Prop)
    (n : ℕ) (t p q : ℝ) : Prop :=
  t ∈ Ioc 0 b ∧ ∃ G : Graph n, good n G ∧
    clockScale (V := Fin n) t * gap G (exp t) < (n:ℝ)⁻¹ ∧
    ∃ f : State G → ℝ, mean (law G (exp t)) f = 0 ∧ normSq (law G (exp t)) f = 1 ∧
    (∀ x, step (heatBath G (exp t)) f x = (1-gap G (exp t))*f x) ∧
    p = mean (normalizedTilt (stateSize G) (fun x => (f x)^2) t) (stateSize G) / N n d ∧
    q = mean (normalizedTilt (stateSize G) (gradientWeight G f) t) (stateSize G) / N n d

def ProfileSubsequence (d : ℕ) (s b δ : ℝ) (good : ∀ n, Graph n → Prop) : Prop :=
  ∀ n : ℕ → ℕ, Tendsto n atTop atTop → ∀ t p q : ℕ → ℝ,
    (∀ i, tinyMode d b good (n i) (t i) (p i) (q i)) →
    ∃ (φ : ℕ → ℕ) (x y z : ℝ), StrictMono φ ∧ Tendsto (t ∘ φ) atTop (𝓝 x) ∧
      Tendsto (p ∘ φ) atTop (𝓝 y) ∧ Tendsto (q ∘ φ) atTop (𝓝 z) ∧
      profileLimit d s x δ y z

variable {d : ℕ} {s B a b δ : ℝ} {good : ∀ n, Graph n → Prop}

theorem mode_uniform (hc : Critical d s B a) (hδ : 0 < δ) (hu : b+δ ≤ 0.05)
    (he : ProfileSubsequence d s b δ good) :
    ∀ᶠ n : ℕ in atTop, ∀ t p q, tinyMode d b good n t p q →
      B < t+δ ∧ p-q ≤ integralWidth d s (t+δ)+3*δ := by
  rw [eventually_atTop]
  by_contra! hn
  choose n hn' hfail using hn
  choose t p q hmode hbad using hfail
  have ht : Tendsto n atTop atTop := tendsto_atTop_mono hn' tendsto_id
  obtain ⟨φ,x,y,z,_,hx,hy,hz,hlim⟩ := he n ht t p q hmode
  have hm : x ∈ Icc 0 b := isClosed_Icc.mem_of_tendsto hx
    (Eventually.of_forall fun i => ⟨(hmode (φ i)).1.1.le,(hmode (φ i)).1.2⟩)
  obtain ⟨i,hi⟩ := (eventual_occupation hc hδ hx hy hz hm.1 (by linarith [hm.2]) hlim).exists
  exact (not_lt.mpr hi.2) (hbad (φ i) hi.1)

theorem occupation_uniform (hc : Critical d s B a) (hδ : 0 < δ) (hu : b+δ ≤ 0.05)
    (he : ProfileSubsequence d s b δ good) :
    ∀ᶠ n : ℕ in atTop, ∀ G : Graph n, good n G →
      ∀ u ≤ b, occupationControl G d s B u δ := by
  filter_upwards [eventually_gt_atTop 0,mode_uniform hc hδ hu he] with n hn h G hG u hu'
  apply Eventually.of_forall
  intro t ht hgap f hm hnorm hf
  let P := mean (normalizedTilt (stateSize G) (fun x => (f x)^2) t) (stateSize G)
  let Q := mean (normalizedTilt (stateSize G) (gradientWeight G f) t) (stateSize G)
  obtain ⟨hB,hw⟩ := h t (P/N n d) (Q/N n d)
    ⟨⟨ht.1,ht.2.trans hu'⟩,G,hG,hgap,f,hm,hnorm,hf,rfl,rfl⟩
  have hp : 0 < N n d := by have := hc.hd; unfold N; positivity
  rw [← sub_div,div_le_iff₀ hp,mul_comm] at hw
  exact ⟨hB,hw⟩

end
end Transition
