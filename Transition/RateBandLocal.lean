import Transition.RateHighLimit
import Transition.RateLowLocal
import Transition.RateLowCut

namespace Transition.Band
noncomputable section
open P8Hardcore Real Finset Filter Classical MeasureTheory Field
open scoped Topology
variable {n d : ℕ} {l τ : ℝ}

/-- Root occupancy and the d neighboring occupancies. -/
abbrev Star (d : ℕ) := ℝ × (Fin d → ℝ)

/-- Coordinates are the high and low parts, their two neighbor sums,
and the exterior product on the low sites. -/
abbrev Row := ℝ × ℝ × ℝ × ℝ × ℝ

def upper (τ x : ℝ) := if τ < x then x else 0
def lower (τ x : ℝ) := if τ < x then 0 else x

def treeRow (τ : ℝ) (x : Star d) : Row :=
  (upper τ x.1, lower τ x.1, ∑ j, upper τ (x.2 j), ∑ j, lower τ (x.2 j),
    if τ < x.1 then 0 else ∏ j, (1-upper τ (x.2 j)))

def graphRow (G : Graph n) (τ : ℝ) (p : Fin n → ℝ) (i : Fin n) : Row :=
  (upper τ (p i),lower τ (p i),rateAdj G (upper τ ∘ p) i,rateAdj G (lower τ ∘ p) i,
    Vacancy.raw G (univ.filter (fun j => τ < p j)) (upper τ ∘ p) i)

def TreeEquation (l : ℝ) (x : Star d) : Prop :=
  0 < x.1 ∧ x.1 ≤ l/(1+l) ∧
  (∀ j, 0 < x.2 j ∧ x.2 j ≤ l/(1+l) ∧ x.1+x.2 j < 1) ∧
  z l x.1 = ∑ j, phi x.1 (x.2 j)

/-- Convergence of the joint empirical law after a nonatom threshold. -/
def Approx {n : ℕ → ℕ} (G : ∀ k, Graph (n k)) (p : ∀ k, Fin (n k) → ℝ)
    (τ : ℝ) (μ : Measure (Star d)) : Prop :=
  ∀ F : Row → ℝ, Continuous F →
    Tendsto (fun k => rateAvg (F ∘ graphRow (G k) τ (p k)))
      atTop (𝓝 (∫ x, F (treeRow τ x) ∂μ))

def Local (d : ℕ) (l : ℝ) (x : Row) :=
  0 ≤ x.2.2.1 ∧ (x.1 = 0 ∨
    (1/(2*L d^10) ≤ x.1 ∧ exp x.2.2.1*x.1 ≤ l*(1-x.1))) ∧
  0 ≤ x.2.1 ∧ 0 ≤ x.2.2.2.2 ∧
  x.2.1*exp x.2.2.2.1 ≤ l*x.2.2.2.2 ∧
  l*x.2.2.2.2 ≤ x.2.1*exp ((1+2*(1/L d^10))*x.2.2.2.1+1)

theorem local_tree {x : Star d} (hL : 100 ≤ L d) (hl : 1 ≤ l) (hl' : 2*l ≤ L d)
    (ht : 1/(2*L d^10) ≤ τ) (ht' : τ ≤ 1/L d^10) (hx : TreeEquation l x) :
    Local d l (treeRow τ x) := by
  obtain ⟨hs,hs',hp,hz⟩ := hx
  have h₀ (j : Fin d) : 0 ≤ upper τ (x.2 j) := by
    unfold upper
    split
    · exact (hp j).1.le
    · exact le_rfl
  let A := fun i => τ < x.2 i
  have hl₀ : 0 < l := by linarith
  have hsl : x.1 < 1 := hs'.trans_lt ((div_lt_one (by linarith)).mpr (by linarith))
  unfold Local
  simp only [treeRow]
  refine ⟨sum_nonneg (s:=univ) (fun j _ => h₀ j),?_⟩
  by_cases hh : τ < x.1
  · have he := rate_local_high (A:=A) univ hl₀ hs hsl
      (p:=x.2) (fun i _ => ⟨(hp i).1.le,(hp i).2.2⟩) hz
    refine ⟨Or.inr ⟨?_,?_⟩,?_⟩
    · simp only [treeRow,upper,if_pos hh]
      exact ht.trans hh.le
    · simpa only [treeRow,upper,if_pos hh,high,A] using he
    · simp [treeRow,lower,hh]
  · have he := rate_local_low (p:=x.2) (A:=A) univ hL hl hl'
      (fun i => ⟨(hp i).1,(hp i).2.1⟩)
      (fun i hi => (le_of_not_gt hi).trans ht') hs ((le_of_not_gt hh).trans ht') hz
    refine ⟨Or.inl (by simp [upper,hh]),?_,?_,?_,?_⟩
    · simpa only [treeRow,lower,if_neg hh] using hs.le
    · simpa only [treeRow,upper,if_neg hh,high,A] using (show 0 < ∏ j, (1-high A x.2 j) from he.1).le
    · simpa only [treeRow,lower,upper,if_neg hh,high,low,A] using he.2.2.2.1
    · simpa only [treeRow,lower,upper,if_neg hh,high,low,A] using he.2.2.2.2

theorem graph_range (G : Graph n) (p : Fin n → ℝ) (hp : ∀ i, 0 ≤ p i ∧ p i ≤ 1)
    (hL : 100 ≤ L d) (ht : τ ≤ 1/L d^10) (i : Fin n) :
    (0 ≤ upper τ (p i) ∧ upper τ (p i) ≤ 1) ∧
    (0 ≤ lower τ (p i) ∧ lower τ (p i) ≤ 1/L d^10) ∧
    (0 ≤ (graphRow G τ p i).2.2.2.2 ∧ (graphRow G τ p i).2.2.2.2 ≤ 1) := by
  have h (j : Fin n) : 0 ≤ upper τ (p j) ∧ upper τ (p j) ≤ 1 := by
    unfold upper
    split
    · exact hp _
    · exact ⟨le_rfl,zero_le_one⟩
  have h₀ (j : Fin n) : 0 ≤ 1-upper τ (p j) := sub_nonneg.mpr (h j).2
  refine ⟨h i,?_,?_⟩
  · have ha : 0 < L d := by linarith
    unfold lower
    split
    · exact ⟨le_rfl,by positivity⟩
    · exact ⟨(hp i).1,(le_of_not_gt ‹_›).trans ht⟩
  · simp only [graphRow,Vacancy.raw,Function.comp_apply]
    split
    · exact ⟨prod_nonneg (fun j _ => h₀ j),
        prod_le_one (fun j _ => h₀ j) (fun j _ => sub_le_self _ (h j).1)⟩
    · exact ⟨le_rfl,zero_le_one⟩

end
end Transition.Band
#print axioms Transition.Band.local_tree
