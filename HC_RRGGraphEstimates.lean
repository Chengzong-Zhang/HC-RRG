import Transition.GeometryLemma
import Transition.GeometryVacancyLemma
import Transition.FixedActivitySemantic

namespace HC_RRG
open Classical Finset Filter Real P8Hardcore Transition
noncomputable section
set_option maxHeartbeats 1500000

-- C.3: labelled simple regular graphs, ordered adjacent vertex pairs
-- (so e(S,S)=2 times the number of internal edges).
def DensePair : Prop :=
  ∀ C : ℝ, 1 ≤ C → ∃ D : ℕ, ∀ d ≥ D,
    (∃! s : ℝ, 0 < s ∧ log (exp 1*d/s) = s/2) ∧
    Native11.graphEvent d fun n G =>
      let κ := (0.000001/(C+1))^2/10000
      let N := (n:ℝ)/d
      let e := fun (S T : Finset (Fin n)) => (((S ×ˢ T).filter (fun ij => G.Adj ij.1 ij.2)).card:ℝ)
      ∀ s : ℝ, 0 < s → log (exp 1*d/s) = s/2 →
        ∀ S T : Finset (Fin n), Disjoint S T →
          let r := (S.card:ℝ)/N
          let u := (T.card:ℝ)/N
          let t := e S S/(2*N)
          1.9*log d ≤ r → r ≤ 2.02*log d →
            e S T ≤ 0.001*log d*T.card → r+u/2 ≤ s+2*κ*t+(d:ℝ)^(-κ/3)

theorem densePair : DensePair := lemma63_semantic_proved

-- C.4: explicit products and arithmetic averages, all three conjuncts
-- on one graph event. Constants 7 and 23 witness the stated absolute O terms.
def WeightedVacancies : Prop :=
  ∀ C : ℝ, 1 ≤ C → ∃ D : ℕ, ∀ d ≥ D,
    Native11.graphEvent d fun n G =>
      let β := (0.000001/(C+1))/10000
      let δ₀ := (d:ℝ)^(-β)
      let y := (d:ℝ)^(-(β/100))
      let N := (n:ℝ)/d
      let L := log d
      ∀ H : Finset (Fin n), ∀ w : Fin n → ℝ,
        (∀ i, 0 ≤ w i ∧ w i ≤ 0.514) → (∀ i ∉ H, w i = 0) →
        let B := (d:ℝ)*((∑ i,w i)/n)
        let R (j : Fin n) := if j ∉ H then (∏ i ∈ univ.filter (G.Adj j), (1-w i)) else 0
        let r (j : Fin n) := min (R j) (δ₀^2)
        let test (Y : Finset (Fin n)) (a : ℝ) :=
          Y ⊆ H ∧ Y.card = ⌊y*N⌋₊ ∧ ∀ i ∈ Y, a*d ≤
            ((univ.filter (fun j => G.Adj i j ∧ j ∉ H)).card:ℝ)
        let hit (Y : Finset (Fin n)) (f : Fin n → ℝ) :=
          (∑ j, if 0 < (Y.filter (G.Adj j)).card then f j else 0)/(n:ℝ)
        let e := ((univ.filter (fun j => δ₀^2 < R j)).card:ℝ)
        ((H.card:ℝ) ≤ 5*N*L*(d:ℝ)^β → B ≤ 0.986*L →
          (d:ℝ)^(-0.99:ℝ) ≤ (∑ j,R j)/n ∧
          ∀ Y, test Y 0.9 → 0.25*y*((∑ j,R j)/n) ≤ hit Y R) ∧
        ((H.card:ℝ) ≤ 10*N*L → 0.984*L ≤ B → B ≤ (1+β/4)*L →
          |((d:ℝ)*((∑ j,r j)/n))/(d*exp (-B))-1| ≤ 7*(d:ℝ)^(-β/3) ∧
          0 < (∑ j,r j)/n ∧ e ≤ L^2*N ∧
          ∀ Y, test Y (1-y) →
            y*(1-(∑ i ∈ Y,w i)/Y.card-23*y) ≤ hit Y r/((∑ j,r j)/n)) ∧
        ((H.card:ℝ) ≤ 10*N*L → (1+β/6)*L ≤ B →
          (d:ℝ)*((∑ j,r j)/n) ≤ 2*(d:ℝ)^(-β/6) ∧ e ≤ L^2*N)

theorem weightedVacancies : WeightedVacancies := lemma64_semantic_proved

end
end HC_RRG
#print axioms HC_RRG.densePair
#print axioms HC_RRG.weightedVacancies
