import Transition.SmallActivitySumBands
import Transition.SmallActivityInherit

namespace Transition
open P8Hardcore Finset Local Part Amp
noncomputable section
open Classical
set_option maxHeartbeats 800000

def SparseResult {m : ℕ} (G : Graph m) (a c B : ℝ) : Prop :=
  ∀ u : Fin m → ℝ, (∀ i, a ≤ u i ∧ u i ≤ 1.05) →
  ∀ g : Field G, Legal G g → Supported G g B → c * E G u g ≤ K G u g

/-- Theorem 8.1 for each host satisfying the two local hypotheses, with
one choice of radius and excess. The support cutoff always uses the host size. -/
def Theorem81 : Prop :=
  ∀ d : ℕ, 3 ≤ d → ∀ a : ℝ, 0 < a → a ≤ 1 →
    ∃ (c η : ℝ) (R : ℕ), 0 < c ∧ 0 < η ∧ 2 ≤ R ∧
      ∀ ρ : ℝ, 0 < ρ → ∃ δ : ℝ, 0 < δ ∧ ∀ n : ℕ, ∀ G : Graph n,
      DegreeLE G d → Balls G R → SparseTo G η (ρ*n) →
      SparseResult G a c (δ*n) ∧
        ∀ (m : ℕ) (f : Fin m → Fin n), Function.Injective f →
          SparseResult (G.comap f) a c (δ*n)

theorem theorem81_proved : Theorem81 := by
  intro d hd a ha ha'
  obtain ⟨γ,hγ,hi⟩ := df_inside hd ha ha'
  obtain ⟨L,hl,ht⟩ := tail_bound hd ha ha'
  obtain ⟨τ,W,α,ζ,par⟩ := parameters hd hγ hl
  obtain ⟨η,q,r,hη,hq,hpart⟩ := lemma101_proved d hd ζ par.z
  let R := 3*r+3
  have hd0 : 0 < d := by omega
  refine ⟨γ/2,η,R,by positivity,hη,by unfold R; omega,?_⟩
  intro ρ hρ
  refine ⟨ζ/d*ρ,by have := par.z; positivity,?_⟩
  intro n G hG hb hs
  have hh (m) (J : Graph m) (hJ : DegreeLE J d) (hB : Balls J R)
      (hS : SparseTo J η (ρ*n)) : SparseResult J a (γ/2) (ζ/d*ρ*n) := by
    obtain ⟨O,hO⟩ := hpart m J hJ
    intro u hu g hg hsup
    rw [mul_assoc (ζ/d)] at hsup
    exact support_bound J u g W hJ hd0 ha hu hg hγ hl hq hO hS hsup
      (show 2*r ≤ R by unfold R; omega) hB hi ht par
  exact ⟨hh n G hG hb hs,fun m f hf => hh m (G.comap f)
    (degree_comap G f hf hG) (balls_inherit G f hf hb) (sparse_inherit G f hf hs)⟩
end
end Transition
#print axioms Transition.theorem81_proved
