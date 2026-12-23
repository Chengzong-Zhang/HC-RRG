import Transition.RootSpec
namespace Transition
noncomputable section
open Real Finset Classical Filter

/-- Lemma 7.2. Counts and products use the actual adjacencies of the simple
graph. The first assertion quantifies over T independently of p and H. -/
def HitSemantic (d n : ℕ) (G : SimpleGraph (Fin n)) :=
  let l := log d
  let hits (Y : Finset (Fin n)) (i : Fin n) := ((Y.filter (G.Adj i)).card:ℝ)
  (∀ T : Finset (Fin n), 1.9992*l ≤ d*(T.card:ℝ)/n → d*(T.card:ℝ)/n ≤ 3*l →
    ((univ.filter fun i => i ∉ T ∧ hits T i < 0.36*l).card:ℝ) ≤ l^4*n/d) ∧
  ∀ (p : Fin n → ℝ), (∀ i, 0 ≤ p i ∧ p i ≤ 0.5002) →
  ∀ H T : Finset (Fin n), T ⊆ H → (∀ i ∈ T, 0.498 < p i) →
  let h (j : Fin n) := if j ∈ H then p j else 0
  let w := d*((∑ i, h i)/n)
  (H.card:ℝ) ≤ 2*n*l^4/d → 1.9992*l ≤ d*(T.card:ℝ)/n →
  (1-8*0.0000001)*l ≤ w → w ≤ l+3*log l →
  let R (i : Fin n) := if i ∉ H then ∏ j ∈ univ.filter (G.Adj i), (1-h j) else 0
  let z (i : Fin n) := min (R i) ((d:ℝ)^(-0.247:ℝ))
  ((univ.filter fun i => i ∉ T ∧ hits T i < 0.36*l).card:ℝ) ≤ l^4*n/d ∧
  |d*((∑ i, z i)/n)-d*exp (-w)| ≤ (d:ℝ)^(-0.243:ℝ) ∧
  d*((∑ i, (z i)^2)/n) ≤ (d:ℝ)^(-0.492:ℝ) ∧
  ∀ Y : Finset (Fin n), Y ⊆ H → d*(Y.card:ℝ)/n ≤ 3*l →
    d*exp (-w)*(d*((∑ i ∈ Y, (1-p i))/n))-(d:ℝ)^(-0.243:ℝ) ≤
      d*((∑ i, z i*min (hits Y i) (20*l))/n)

def Lemma72Semantic : Prop :=
  ∃ D : ℕ, ∀ d ≥ D, ∀ ε : ℝ, 0 < ε → ∃ n₀ : ℕ, ∀ n ≥ n₀, Even (n*d) → d < n →
    let Ω := {G : SimpleGraph (Fin n) // ∀ v, (G.neighborSet v).ncard = d}
    0 < Fintype.card Ω ∧
    1-ε ≤ ((univ.filter (fun G : Ω => HitSemantic d n G.val)).card:ℝ)/Fintype.card Ω

end
end Transition
#print axioms Transition.Lemma72Semantic
