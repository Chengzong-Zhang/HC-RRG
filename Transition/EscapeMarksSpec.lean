import Transition.RootSpec

namespace Transition.EscapeMarks
open Classical Finset Real
noncomputable section

def EscapeMarksNative (d : ℕ) (s : ℝ) {n : ℕ} (G : SimpleGraph (Fin n)) : Prop :=
  let l := log d
  let N := (n:ℝ)/d
  let K := ⌊0.001*l⌋₊
  let e := (d:ℝ)^(-0.202:ℝ)
  ∀ S : Finset (Fin n), G.IsIndepSet (↑S : Set (Fin n)) →
    ⌊(s-(d:ℝ)^(-0.33:ℝ))*N⌋₊ ≤ S.card →
    (∀ H ⊆ S, (H.card:ℝ)/N ≤ 0.06*l →
      (((univ \ S).filter
        (fun v => ((S \ H).filter (G.Adj v)).card < 3*K)).card:ℝ) ≤
        ((H.card:ℝ)/N/3+e)*N) ∧
    ∀ B : Finset (Fin n), G.IsIndepSet (↑B : Set (Fin n)) → Disjoint S B →
      (B.card:ℝ)/N ≤ 0.02*l → ∀ z : ℝ, 0 < z → z ≤ 1.05 →
      let θ := z/(1+z)
      let ρ := 1-θ
      let Sᵢ (i : ℕ) := S.filter fun u => (B.filter (G.Adj u)).card = i
      let k (v : Fin n) (i : ℕ) := ((Sᵢ i).filter (G.Adj v)).card
      let x (i : ℕ) : ℝ := (if i = 0 then ρ else 1) * ((Sᵢ i).card/N)
      let F := d*z*exp (-(B.card:ℝ)/N-θ*((Sᵢ 0).card/N))
      let V := univ.filter fun v => v ∉ S ∧ v ∉ B ∧ ∀ u ∈ B, ¬ G.Adj v u
      let D (f : Fin n → ℝ) := z/N * ∑ v ∈ V, ρ^(k v 0)*f v
      F*(1-e) ≤ D (fun _ => 1) ∧
      (∀ i < K, F*(x i-e) ≤ D (fun v => k v i)) ∧
      F*((∑ i ∈ range K, x i/((i:ℝ)+1))-3-e) ≤
        D (fun v => max ((∑ i ∈ range K, (k v i:ℝ)/((i:ℝ)+1))-3) 0)

def EscapeMarksSemantic : Prop :=
  ∃ D : ℕ, ∀ d ≥ D, ∀ s > (0:ℝ), log (exp 1*d/s) = s/2 →
  ∀ ε : ℝ, 0 < ε → ∃ n₀ : ℕ, ∀ n ≥ n₀, Even (n*d) → d < n →
    let Ω := {G : SimpleGraph (Fin n) // ∀ v, (G.neighborSet v).ncard = d}
    0 < Fintype.card Ω ∧
      1-ε ≤ ((univ.filter (fun G : Ω => EscapeMarksNative d s G.val)).card:ℝ)/Fintype.card Ω

end
end Transition.EscapeMarks
