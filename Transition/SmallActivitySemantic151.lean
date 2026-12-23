import Transition.SmallActivityLemma151
import Transition.SmallActivitySemantic91
namespace Transition
open P8Hardcore Finset Real Local Filter Topology
noncomputable section
open Classical
set_option maxHeartbeats 1000000

namespace Native151
section
variable {V : Type} [Fintype V] (G : SimpleGraph V) (z : ℝ) (f : State G → ℝ)

def D := ∑ X, Native91.law G (fun _ => z) X *
  ∑ i, if hi : Available G X i then z*(f (insertState G X i hi)-f X)^2 else 0

def neg (X : State G) := ∑ i, if i ∈ X.val then f X - f (eraseState G X i)
  else if hi : Available G X i then z*(f X - f (insertState G X i hi)) else 0

end

variable {n : ℕ} (G : Graph n) (z : ℝ) (f : State G → ℝ)

def U (i : Fin n) (X : State G) :=
  √z * (if hi : Available G X i then f (insertState G X i hi)-f X else 0) / f X

def Q (X : State G) := ∑ i, (U G z f i X)^2

def J := ∑ X, Native91.law G (fun _ => z) X *
  ∑ i, if hi : Available G X i then
    z * f X * f (insertState G X i hi) *
      ∑ j, (U G z f j X - U G z f j (insertState G X i hi))^2
  else 0

def second := ∑ X, (f X ^ 2 * Native91.law G (fun _ => z) X) * Q G z f X ^ 2

def data (d : ℕ) (α : ℝ) (t : State G → ℝ) :=
  (∀ i, (univ.filter (G.Adj i)).card ≤ d) ∧
  1/(2*(d:ℝ)) ≤ z ∧ z ≤ 1.05 ∧ 0 ≤ α ∧
  (∑ X, Native91.law G (fun _ => z) X * f X ^ 2) = 1 ∧ 0 < D G z f ∧
  ∀ X, 0 < f X ∧ neg G z f X / f X = t X ∧ t X = α * log (f X ^ 2)

theorem euler {d : ℕ} (hd : 3 ≤ d) {α : ℝ} {t : State G → ℝ}
    (h : data G z f d α t) : Relative.Euler G f t d z α := by
  obtain ⟨hG,hz,hz',ha,hn,hD,hf⟩ := h
  have h0 : 0 < (d:ℝ) := Nat.cast_pos.mpr (by omega)
  have hp : 0 < z := lt_of_lt_of_le (by positivity) hz
  refine ⟨?_,hz,hz',ha,hn,hD,?_⟩
  · intro i
    have he : ((univ.filter (G.Adj i)) : Set (Fin n)) = G.neighborSet i := by ext; simp
    rw [← he,Set.ncard_coe_Finset]
    exact hG i
  intro X
  rw [negativeGenerator_rates G (fun _ => z) (fun _ => hp)]
  exact hf X
end Native151

def Lemma151Semantic : Prop :=
  ∀ d : ℕ, 3 ≤ d → ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
    ∀ (n : ℕ → ℕ) (G : ∀ k, Graph (n k)) (z α : ℕ → ℝ)
      (f t : ∀ k, State (G k) → ℝ), Tendsto n atTop atTop →
      Tendsto α atTop (𝓝 0) →
      (∀ᶠ k in atTop, Native151.data (G k) (z k) (f k) d (α k) (t k)) →
      let A := fun k => Native151.D (G k) (z k) (f k)
      (∀ᶠ k in atTop,
        (∀ X i (hi : Available (G k) X i),
          let Y := insertState (G k) X i hi
          c ≤ f k Y / f k X ∧ f k Y / f k X ≤ C ∧ |t k Y - t k X| ≤ C * α k) ∧
        (∀ X, |t k X| ≤ C*n k*α k) ∧ Native151.J (G k) (z k) (f k) ≤ C*A k) ∧
      Tendsto (fun k => Native151.D (G k) (z k)
        (fun X => f k X * √(Native151.Q (G k) (z k) (f k) X)) / ((n k:ℝ)*A k))
          atTop (𝓝 0) ∧
      Tendsto (fun k => Native151.second (G k) (z k) (f k) / ((n k:ℝ)*A k)) atTop (𝓝 0)

theorem lemma151_semantic_of (root : Lemma151) : Lemma151Semantic := by
  intro d hd
  obtain ⟨C,hC,h⟩ := root d hd
  have hc : 0 < C := by linarith
  refine ⟨1/C,4*C,by positivity,by positivity,?_⟩
  intro n G z α f t hn ha hdata
  have hi := hdata.mono fun k hk => Native151.euler _ _ _ hd hk
  obtain ⟨he,hr,hs⟩ := h n G z α f t hn ha hi
  refine ⟨?_,hr,hs⟩
  filter_upwards [hi,he] with k hk he'
  have ha' := hk.2.2.2.1
  have hp := hk.2.2.2.2.2.1
  refine ⟨?_,he'.2.1,he'.2.2.trans (mul_le_mul_of_nonneg_right (by linarith : C ≤ 4*C) hp.le)⟩
  intro X i hi'
  obtain ⟨hl,hu,ht⟩ := he'.1 X i hi'
  exact ⟨hl,hu.trans (by linarith),ht.trans (mul_le_mul_of_nonneg_right (by linarith) ha')⟩

theorem lemma151_semantic_proved : Lemma151Semantic := lemma151_semantic_of lemma151_proved
end
end Transition
#print axioms Transition.lemma151_semantic_proved