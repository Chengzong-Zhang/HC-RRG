import Transition.GeometryVacancyFineNearPair
import Transition.GeometryVacancyFineNearCompact
namespace Transition.Field.Fine.Refined
noncomputable section
open Real P8Hardcore Finset Classical Filter Vacancy Band MeasureTheory Empirical
open scoped Topology
attribute [local instance high] Small.stateFintype
set_option maxHeartbeats 4000000
variable {d : ℕ} {B δ s t D : ℝ}
  {n : ℕ → ℕ} {G : ∀ k, Graph (n k)} {b : ℕ → ℝ}
  {u : ∀ k, State (G k) → ℝ}

variable {P : ∀ k, Graph k → Prop}

/-- Every sequence in the event has vanishing density of cyclic
neighborhoods, and gradient tilts avoid the low-occupation region. -/
def Exclusion (d : ℕ) (P : ∀ n, Graph n → Prop) :=
  (∀ n G, P n G → Refined.Event d n G) ∧
  ∀ (n : ℕ → ℕ) (G : ∀ k, Graph (n k)), Tendsto n atTop atTop → (∀ k, P (n k) (G k)) →
    (∀ R, Tendsto (fun i => badRootFraction (G i) R) atTop (𝓝 0)) ∧
    ∀ (b : ℕ → ℝ) (t : ℝ), Tendsto b atTop (𝓝 t) →
      (∀ k, 0 < b k ∧ b k ≤ log 1.05) →
      ∀ (f : ∀ k, State (G k) → ℝ), (∀ k, Mode d (G k) (b k) (f k)) →
        rare d G b (fun k => gradientEnvelope (G k) (b k) (f k))

theorem occupation_pair (q : Degree d) (r : Regime d) (hs : Scale d s)
    (hr : rangeChoice d B δ) (hP : Exclusion d P)
    (hw : Tendsto n atTop atTop) (hg : ∀ k, P (n k) (G k))
    (ht : Tendsto b atTop (𝓝 t)) (hb : ∀ k, b k ∈ Set.Ioc (0:ℝ) B)
    (hm : ∀ k, Mode d (G k) (b k) (u k)) :
    ∃ (φ : ℕ → ℕ) (y z : ℝ), StrictMono φ ∧ Tendsto (b ∘ φ) atTop (𝓝 t) ∧
      Tendsto (fun k => expectation (G (φ k)) d (b (φ k)) (u (φ k))) atTop (𝓝 y) ∧
      Tendsto (fun k => expectation (G (φ k)) d (b (φ k))
        (gradientEnvelope (G (φ k)) (b (φ k)) (u (φ k)))) atTop (𝓝 z) ∧
      profileLimit d s t δ y z := by
  have he (i) := hP.1 _ _ (hg i)
  have hn (i) := (he i).2.2.2.2
  have hreg (i) := (he i).1.1.2
  obtain ⟨hbad,hr₁⟩ := hP.2 n G hw hg
  have h₀ : t ∈ Set.Icc (0:ℝ) B := isClosed_Icc.mem_of_tendsto ht
    (Eventually.of_forall fun i => ⟨(hb i).1.le,(hb i).2⟩)
  have h₁ (i) := mode_pair (G i) (hn i) (fun j => (hreg i j).le) (hr.bound (hb i).2) (hm i)
  have h₂ : 0 ≤ limitBudget d := by unfold limitBudget; positivity
  have h₃ : Sample d G b t u (limitBudget d) :=
    ⟨hn,hw,hreg,hbad,Eventually.of_forall he,ht,fun i => (hm i).norm,h₂,fun i => (h₁ i).2.1⟩
  have h₄ : Sample d G b t (fun i => gradientEnvelope (G i) (b i) (u i)) (limitBudget d) :=
    ⟨hn,hw,hreg,hbad,Eventually.of_forall he,ht,fun i => (h₁ i).1,h₂,fun i => (h₁ i).2.2.1⟩
  apply compact_pair q r hs h₀.1 h₀.2 hr h₃ h₄
  apply hr₁ b t ht _ u hm
  intro k
  refine ⟨(hb k).1,?_⟩
  rw [← log_exp (b k)]
  exact log_le_log (exp_pos _) (hr.bound (hb k).2)

end
end Transition.Field.Fine.Refined
#print axioms Transition.Field.Fine.Refined.occupation_pair
