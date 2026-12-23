import Transition.RelaxedNative51

namespace Transition.Relaxed
open Real Filter Finset P8Hardcore Native51
noncomputable section
open Classical

def nativeDegree (d : ℕ) :=
  let scale := fun s : ℝ => 0 < s ∧ Real.log (exp 1*d/s) = s/2
  (∃! s, scale s) ∧ ∀ s, scale s →
    (∃! b, critical d s 1 b) ∧ (∃! b, critical d s 0 b) ∧
    ∀ b c, critical d s 1 b → critical d s 0 c → b < c

def nativeWhp (d : ℕ) (A : ∀ n : ℕ, SimpleGraph (Fin n) → Prop) :=
  ∀ ε : ℝ, 0 < ε → ∃ n₀ : ℕ, ∀ n ≥ n₀, Even (n*d) → d < n →
    let Ω := {G : SimpleGraph (Fin n) // ∀ v, (G.neighborSet v).ncard = d}
    0 < Fintype.card Ω ∧
      1-ε ≤ ((univ.filter (fun G : Ω => A n G.val)).card:ℝ)/Fintype.card Ω

def native52Event (C : ℝ) (d n : ℕ) (G : Graph n) :=
  let l := Real.log d
  let M := (n:ℝ)/d
  let e := ((d:ℝ)*l)^(-0.5:ℝ)
  ∀ s : ℝ, 0 < s → Real.log (exp 1*d/s) = s/2 → ∀ σ : Bool,
    let m := ⌊(s-(if σ then (d:ℝ)^(-(2/3):ℝ) else e/l))*M⌋₊
    (∃ S : Finset (Fin n), G.IsIndepSet (↑S : Set (Fin n)) ∧ S.card = m) ∧
    ∀ β, critical d s (if σ then 1 else 0) β →
      ∀ S : Finset (Fin n), G.IsIndepSet (↑S : Set (Fin n)) → S.card = m →
      ∀ H : SimpleGraph (Fin n),
        (∀ u v, H.Adj u v ↔ G.Adj u v ∧ (σ = true ∨ u ∈ S ∨ v ∈ S)) →
        ∀ b : ℝ, 0 ≤ b → b ≤ β+(d:ℝ)^(-0.1:ℝ) →
        ∀ j : ℕ, (j:ℝ) ≤ 5*M/l →
          let x := (j:ℝ)/M
          let Z := (∑ X : State H with (X.val \ S).card = j,
            exp b ^ X.val.card)/(1+exp b)^S.card
          0 < Z ∧ |Real.log Z/M - (x*log (exp 1*d/x)+x*b
            -(if σ then (1:ℝ) else 0)*x^2/2+s*log ((1+exp (b-x))/(1+exp b)))| ≤ C*e

def Lemma52Semantic : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∃ D : ℕ, ∀ d ≥ D, nativeDegree d ∧ nativeWhp d (native52Event C d)

def fine_starts {n : ℕ} (G : Graph n) (d : ℕ) (s v z : ℝ) :=
  ∀ X : State G,
    ⌊(s-((d:ℝ)*log d)^(-0.5:ℝ)/log d)*((n:ℝ)/d)⌋₊ ≤ X.val.card →
    1-exp (-exponent n d v) ≤ tv (update G z) (μ G z) ⌈exp (exponent n d v)⌉₊ X

def native53Event (K : ℝ) (d n : ℕ) (G : Graph n) :=
  ∀ s, (0 < s ∧ Real.log (exp 1*d/s) = s/2) → ∀ v : ℝ,
    K*((d:ℝ)^(-(1/3):ℝ) * (Real.log d)^(-(2/3):ℝ)) ≤ v → v ≤ 0.01/Real.log d →
    (∀ b z, critical d s 1 b → 0 < z → b+v ≤ Real.log z → z ≤ 1.05 → lower G d v z) ∧
    (∀ b z, critical d s 0 b → 0 < z → b+v ≤ Real.log z → z ≤ 1.05 → fine_starts G d s v z)

def Corollary53Semantic : Prop :=
  ∃ K : ℝ, 0 < K ∧ ∃ D : ℕ, ∀ d ≥ D, nativeDegree d ∧ nativeWhp d (native53Event K d)

end
end Transition.Relaxed
