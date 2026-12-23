import Transition.SmallActivityTheorem81
import Transition.SmallActivitySemantic91

namespace Transition
open P8Hardcore Finset Local Part Amp
open scoped Sym2
noncomputable section
open Classical
set_option maxHeartbeats 800000

namespace Native81
variable {m : ℕ} (G : Graph m)

def bound (a c B : ℝ) :=
  ∀ u : Fin m → ℝ, (∀ i, a ≤ u i ∧ u i ≤ 1.05) →
    ∀ g : Fin m → State G → ℝ,
      (∀ X, ((univ.filter fun i => Available G X i ∧ g i X ≠ 0).card:ℝ) ≤ B) →
        c * Native91.energy G u g ≤ Native91.quadratic G u g

theorem bound_of {a c B : ℝ} (h : SparseResult G a c B) : bound G a c B := by
  intro u hu g hg
  rw [Native91.energy_eq,Native91.quadratic_eq]
  refine h u hu _ (fun i X hn => if_neg hn) (fun X => ?_)
  have he : support G (Native91.clip G g) X =
      univ.filter (fun i => Available G X i ∧ g i X ≠ 0) := by
    ext i
    by_cases hi : Available G X i <;> simp [support,Native91.clip,hi]
  rw [he]
  exact hg X

def spatial (R : ℕ) :=
  ∀ i, let B := univ.filter fun j => ∃ p : G.Walk i j, p.length ≤ R
       let J := G.comap (fun j : ↥B => j.val)
       J.IsAcyclic ∨ ∃ x y, (J.deleteEdges {s(x,y)}).IsAcyclic

def sparse (η size : ℝ) :=
  ∀ U : Finset (Fin m), (U.card:ℝ) ≤ size →
    (((U ×ˢ U).filter (fun e => G.Adj e.1 e.2 ∧ e.1 < e.2)).card:ℝ) ≤
      (1+η)*U.card

theorem edge_of {η size : ℝ} (h : sparse G η size) : SparseTo G η size := by
  intro U hu
  have he : edges G U (fun _ _ => True) = (U ×ˢ U).filter (fun e =>
      G.Adj e.1 e.2 ∧ e.1 < e.2) := by simp [edges]
  rw [← edge_total,he]
  linarith [h U hu]

end Native81

/-- Direct Gibbs law and raw sums over legal coordinates. Each unordered
edge of a set is counted by its unique increasing orientation. -/
def Theorem81Semantic : Prop :=
  ∀ d : ℕ, 3 ≤ d → ∀ a : ℝ, 0 < a → a ≤ 1 →
    ∃ (c η : ℝ) (R : ℕ), 0 < c ∧ 0 < η ∧ 2 ≤ R ∧
      ∀ ρ : ℝ, 0 < ρ → ∃ δ : ℝ, 0 < δ ∧ ∀ n : ℕ, ∀ G : Graph n,
      (∀ i, (univ.filter (G.Adj i)).card ≤ d) →
      Native81.spatial G R → Native81.sparse G η (ρ*n) →
      Native81.bound G a c (δ*n) ∧
        ∀ (m : ℕ) (f : Fin m → Fin n), Function.Injective f →
          Native81.bound (G.comap f) a c (δ*n)

theorem theorem81_semantic_of (root : Theorem81) : Theorem81Semantic := by
  intro d hd a ha ha'
  obtain ⟨c,η,R,hc,hη,hR,h⟩ := root d hd a ha ha'
  refine ⟨c,η,R,hc,hη,hR,?_⟩
  intro ρ hρ
  obtain ⟨δ,hδ,h'⟩ := h ρ hρ
  refine ⟨δ,hδ,?_⟩
  intro n G hG hb hs
  have hdeg : DegreeLE G d := by
    intro i
    have he : ((univ.filter (G.Adj i)) : Set (Fin n)) = G.neighborSet i := by ext; simp
    rw [← he,Set.ncard_coe_Finset]
    exact hG i
  obtain ⟨h0,hf⟩ := h' n G hdeg hb (Native81.edge_of G hs)
  exact ⟨Native81.bound_of G h0,fun m f hi => Native81.bound_of _ (hf m f hi)⟩

theorem theorem81_semantic_proved : Theorem81Semantic :=
  theorem81_semantic_of theorem81_proved
end
end Transition
#print axioms Transition.theorem81_semantic_proved
