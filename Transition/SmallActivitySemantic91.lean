import Transition.SmallActivityLemma91

namespace Transition
open P8Hardcore Local Finset Real
open scoped Sym2
noncomputable section
open Classical
set_option maxHeartbeats 800000

def Lemma91 : Prop :=
  ∀ d : ℕ, 3 ≤ d → ∀ a : ℝ, 0 < a → a ≤ 1 →
    ∃ C γ : ℝ, 0 < C ∧ 0 < γ ∧
      ∀ (V : Type) [Fintype V] (G : SimpleGraph V), DegreeLE G d → SingleCycle G →
      ∀ u : V → ℝ, (∀ i, a ≤ u i ∧ u i ≤ 1.05) →
        LocalBounds G u C γ ∧
        ∀ (W : Type) [Fintype W] (e : W → V), Function.Injective e →
          LocalBounds (G.comap e) (u ∘ e) C γ

theorem lemma91_proved : Lemma91 := lemma91

namespace Native91
variable {V : Type} [Fintype V] (G : SimpleGraph V) (u : V → ℝ)

def law (X : State G) :=
  (∏ i ∈ X.val, u i) / ∑ Y : State G, ∏ i ∈ Y.val, u i

def energy (g : V → State G → ℝ) := ∑ X : State G, law G u X *
  (∑ i, if Available G X i then u i * (g i X)^2 else 0)

def entry (g : V → State G → ℝ) (X : State G) (i j : V) :=
  if Available G X i then
    if hj : Available G X j then
      if i = j then (1 + u i) * u i * (g i X)^2
      else if G.Adj i j then u i * u j * g i X * g j X
      else u i * u j * (g i (insertState G X j hj) - g i X)^2
    else 0
  else 0

def quadratic (g : V → State G → ℝ) :=
  ∑ X : State G, law G u X * ∑ i, ∑ j, entry G u g X i j

def bounds (C γ : ℝ) : Prop :=
  (∀ f : State G → ℝ,
    let m := ∑ X, law G u X * (f X)^2
    (∑ X, law G u X * ((f X)^2 * (log ((f X)^2) - log m))) ≤
      C * (∑ X, law G u X * ∑ i, if h : Available G X i then
        u i * (f (insertState G X i h) - f X)^2 else 0)) ∧
  (∀ g : V → State G → ℝ, γ * energy G u g ≤ quadratic G u g)

def clip (g : V → State G → ℝ) (i : V) (X : State G) :=
  if Available G X i then g i X else 0

theorem energy_eq (g : V → State G → ℝ) : energy G u g = E G u (clip G g) := by
  unfold E energy
  rw [sum_comm (s:= (univ : Finset V))]
  refine sum_congr rfl fun X _ => ?_
  rw [mul_sum]
  apply sum_congr rfl
  intro i _
  by_cases hi : Available G X i <;> simp [clip,hi,law,hardCore,weight,partition]

omit [Fintype V] in
theorem entry_eq (g : V → State G → ℝ) (X : State G) (i j : V) :
    entry G u g X i j = polar G u (clip G g) (clip G g) X i j := by
  by_cases hij : i = j
  · subst j
    by_cases hi : Available G X i <;> simp [entry,polar,clip,hi,pow_two]
  by_cases hadj : G.Adj i j
  · by_cases hi : Available G X i <;> by_cases hj : Available G X j <;>
      simp [entry,polar,clip,hi,hj,hij,hadj,mul_assoc]
  by_cases hj : Available G X j
  · have hh : Available G (insertState G X j hj) i ↔ Available G X i := by
      rw [available_insert_iff]
      simp [hij,hadj]
    by_cases hi : Available G X i <;>
      simp [entry,polar,clip,hi,hj,hij,hadj,hh,birthGradient,pow_two]
  · simp [entry,polar,hj,hij,hadj,birthGradient]

theorem quadratic_eq (g : V → State G → ℝ) : quadratic G u g = K G u (clip G g) := by
  unfold quadratic K fieldSum
  simp only [entry_eq,mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm]
  rfl

theorem bounds_of_local {C γ} (h : LocalBounds G u C γ) : bounds G u C γ := by
  constructor
  · intro f
    have he := h.1 f
    rw [E_gradient] at he
    refine Eq.trans_le ?_ he
    change (∑ X, hardCore G u X * ((f X)^2 *
      (log ((f X)^2) - log (mean (hardCore G u) (fun Y => (f Y)^2))))) = _
    simp only [phiEnt,mean,mul_sub,← mul_assoc,sum_sub_distrib,← sum_mul]
  · intro g
    rw [energy_eq,quadratic_eq]
    exact h.2 _ (fun _ _ h => if_neg h)
end Native91

/-- Statement using the explicit Gibbs weights and the ordered double sum
on legal sites, allowing arbitrary values off those sites. -/
def Lemma91Semantic : Prop :=
  ∀ d : ℕ, 3 ≤ d → ∀ a : ℝ, 0 < a → a ≤ 1 →
    ∃ C γ : ℝ, 0 < C ∧ 0 < γ ∧
      ∀ (V : Type) [Fintype V] (G : SimpleGraph V),
      (∀ i, (univ.filter (G.Adj i)).card ≤ d) →
      (G.IsAcyclic ∨ ∃ i j, (G.deleteEdges {s(i,j)}).IsAcyclic) →
      ∀ u : V → ℝ, (∀ i, a ≤ u i ∧ u i ≤ 1.05) →
        Native91.bounds G u C γ ∧
        ∀ (W : Type) [Fintype W] (e : W → V), Function.Injective e →
          Native91.bounds (G.comap e) (u ∘ e) C γ

theorem lemma91_semantic_of (root : Lemma91) : Lemma91Semantic := by
  intro d hd a ha ha'
  obtain ⟨C,γ,hC,hγ,h⟩ := root d hd a ha ha'
  refine ⟨C,γ,hC,hγ,?_⟩
  intro V hV G hdeg hs u hu
  have hG : DegreeLE G d := by
    intro i
    have he : ((univ.filter (G.Adj i) : Finset V) : Set V) = G.neighborSet i := by ext; simp
    rw [← he,Set.ncard_coe_Finset]
    exact hdeg i
  obtain ⟨hg,hpin⟩ := h V G hG hs u hu
  refine ⟨Native91.bounds_of_local _ _ hg,?_⟩
  intro W hW e he
  exact Native91.bounds_of_local _ _ (hpin W e he)

theorem lemma91_semantic_proved : Lemma91Semantic := lemma91_semantic_of lemma91_proved

end
end Transition
#print axioms Transition.lemma91_proved
#print axioms Transition.lemma91_semantic_proved
