import Transition.SmallActivityClosingDiagonal
import Transition.SmallActivityTruncSupport
import Transition.SmallActivityDiffuse
namespace Transition.Bridge
open P8Hardcore Finset Real Local Filter Topology
noncomputable section
open Classical
set_option maxHeartbeats 1200000
variable {d : ℕ} {n : ℕ → ℕ} {G : ∀ i, Graph (n i)} {v : ℕ → ℝ}
  {g : ∀ i, Field (G i)} {R : ∀ i, State (G i) → ℝ} {T : ℕ → Option ℕ}

def IncreasingCut (T : ℕ → Option ℕ) :=
  ∀ k, ∀ᶠ i in atTop, ∀ r, T i = some r → k ≤ r

def DiffuseLower (n : ℕ → ℕ) (G : ∀ i, Graph (n i)) (v : ℕ → ℝ)
    (R : ∀ i, State (G i) → ℝ) (T : ℕ → Option ℕ) :=
  let u := RandomMark.uniform n v
  ∀ M : ℝ, 0 ≤ M → ∀ h : ∀ i, Field (G i),
    (∀ᶠ i in atTop, Legal (G i) (h i) ∧ E (G i) (u i) (h i) ≤ 1 ∧
      Spread.Diffuse (G i) (u i) (h i) (R i) M) →
    ∀ ε : ℝ, 0 < ε → ∀ᶠ i in atTop,
      E (G i) (u i) (h i) / 4 - ε ≤ Angle.trunc (G i) (u i) (h i) (T i)

def Envelope (n : ℕ → ℕ) (G : ∀ i, Graph (n i)) (v : ℕ → ℝ)
    (R : ∀ i, State (G i) → ℝ) :=
  let u := RandomMark.uniform n v
  (∀ᶠ i in atTop, (∀ X, 0 ≤ R i X) ∧ mean (hardCore (G i) (u i)) (fun X => R i X^2) = 1) ∧
  Tendsto (fun i => birthEnergy (G i) (u i) (R i) / (n i:ℝ)) atTop (𝓝 0)

def angularRad (G : ∀ i, Graph (n i)) (v : ℕ → ℝ) (g : ∀ i, Field (G i)) :=
  fun i => Angle.rad (G i) (RandomMark.uniform n v i) (g i)

theorem rad_envelope (h : Closing.UnitAngular n G v g) : Envelope n G v (angularRad G v g) := by
  obtain ⟨⟨_,_,hg⟩,hr⟩ := h
  exact ⟨hg.mono fun i hi => ⟨Angle.rad_nonneg _ _ _,hi.2.2.1⟩,hr⟩

theorem large_width (d : ℕ) {C ε : ℝ} (he : 0 < ε) :
    ∃ W : ℝ, 1 ≤ W ∧ (π^2*(1+2.1*d)/W^2)*(C+1) ≤ ε := by
  have ht : Tendsto (fun i : ℕ => (π^2*(1+2.1*d)/(i:ℝ)^2)*(C+1)) atTop (𝓝 0) := by
    have ht0 : Tendsto (fun i : ℕ => (i:ℝ)⁻¹) atTop (𝓝 0) :=
      (tendsto_natCast_atTop_atTop (R:=ℝ)).inv_tendsto_atTop
    have h := (ht0.pow 2).const_mul
      (π^2*(1+2.1*d))
    simpa only [div_eq_mul_inv,inv_pow,zero_pow (by decide : 2 ≠ 0),mul_zero,zero_mul]
      using h.mul_const (C+1)
  obtain ⟨i,hi,h⟩ := ((eventually_ge_atTop 1).and (ht.eventually (ge_mem_nhds he))).exists
  exact ⟨i,by exact_mod_cast hi,h⟩

theorem compact_of_diffuse (hd : 3 ≤ d) {a : ℝ} (ha : 0 < a) (ha' : a ≤ 1)
    (hh : RandomMark.Hosts n G)
    (hv : ∀ᶠ i in atTop, DegreeLE (G i) d ∧ a ≤ v i ∧ v i ≤ 1.05)
    (hg : Closing.UnitAngular n G v g) (ht : IncreasingCut T)
    (hf : DiffuseLower n G v (angularRad G v g) T) :
    ∃ b : ℝ, 0 < b ∧ ∀ᶠ i in atTop, b ≤ Angle.trunc (G i) (RandomMark.uniform n v i) (g i) (T i) := by
  obtain ⟨c,η,r,hc,hη,_,hs⟩ := sparseSupportTruncated_proved d hd a ha ha'
  obtain ⟨ρ,hρ,hgraph⟩ := hh r η hη
  obtain ⟨δ,hδ,hsp⟩ := hs ρ hρ
  obtain ⟨C,hC,hunit⟩ := hg.1
  let b := min c (1/4)/3
  have hb : 0 < b := by unfold b;positivity
  obtain ⟨W,hW,herr⟩ := large_width d (C:=C) hb
  let B := 1/√δ
  let M := B^2 * exp (2*W)
  let u := RandomMark.uniform n v
  let F (i : ℕ) (h : Field (G i)) := Legal (G i) h ∧ E (G i) (u i) h ≤ 1 ∧
    Spread.Diffuse (G i) (u i) h (angularRad G v g i) M ∧
    min c (1/4) + (Angle.trunc (G i) (u i) h (T i) - E (G i) (u i) h/4) ≤
      Angle.trunc (G i) (u i) (g i) (T i) + b
  have hex : ∀ᶠ i in atTop, ∃ h, F i h := by
    filter_upwards [hgraph,hv,hunit,ht r] with i hgraph hv hu ht
    have hm (j) : a ≤ u i j ∧ u i j ≤ 1.05 := hv.2
    have hp (j) := ha.trans_le (hm j).1
    obtain ⟨h,hl,he,hD,ht'⟩ := Angle.spread_reduction (G i) (u i) (g i)
      hv.1 ha hm hu.1 hδ le_rfl hW (hsp _ _ hv.1 hgraph.1 hgraph.2).1
    refine ⟨h,hl,he.trans_eq hu.2.1,?_,?_⟩
    · intro X j
      unfold angularRad
      rw [Angle.rad_sq _ _ _ hp]
      exact hD X j
    have hx := ht' (T i) ht
    have hE : E (G i) (u i) (g i) = 1 := hu.2.1
    rw [hE,mul_one] at hx
    have hI : Angle.I (G i) (u i) (g i) ≤ C := hu.2.2.2.2
    exact hx.trans (add_le_add le_rfl ((mul_le_mul_of_nonneg_left
      (add_le_add hI le_rfl) (by positivity)).trans herr))
  have hsel (i : ℕ) : ∃ h, (∃ h, F i h) → F i h := by
    by_cases he : ∃ h, F i h
    · obtain ⟨h,hf⟩ := he
      exact ⟨h,fun _ => hf⟩
    exact ⟨g i,fun h => (he h).elim⟩
  choose h hgood using hsel
  have hF := hex.mono fun i hi => hgood i hi
  have hdiff := hf M (by unfold M;positivity) h
    (hF.mono fun i hi => ⟨hi.1,hi.2.1,hi.2.2.1⟩) b hb
  refine ⟨b,hb,?_⟩
  filter_upwards [hF,hdiff] with i hi hd'
  have hx := hi.2.2.2
  change E (G i) (u i) (h i)/4-b ≤ Angle.trunc (G i) (u i) (h i) (T i) at hd'
  change b ≤ Angle.trunc (G i) (u i) (g i) (T i)
  unfold b at hx hd' ⊢
  linarith only [hx,hd']
end
end Transition.Bridge
#print axioms Transition.Bridge.compact_of_diffuse