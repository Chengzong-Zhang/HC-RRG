import Transition.RelaxedTheorem51

namespace Transition.Relaxed.Native51
open Real Filter Finset P8Hardcore
noncomputable section
open Classical
variable {n d : ℕ} {s b z : ℝ} (G : Graph n)

def critical (d : ℕ) (s σ b : ℝ) :=
  let g := fun a : ℝ =>
    Real.log d - Real.log a + b - σ*a - s*(exp (b-a)/(1+exp (b-a)))
  let I := Set.Icc (1/Real.log d) (4/Real.log d)
  0 < b ∧ b < Real.log 1.05 ∧ (∀ a ∈ I, 0 ≤ g a) ∧ ∃ a ∈ I, g a = 0

theorem critical_one : critical d s 1 b ↔ Turn d s b := by
  simp only [critical,one_mul,Turn,slope,h,L]

theorem critical_zero : critical d s 0 b ↔ RelaxTurn d s b := by
  have he (x : ℝ) : slope d s x b + x =
      Real.log d - Real.log x + b - 0*x - s*(exp (b-x)/(1+exp (b-x))) := by
    unfold slope h L
    ring
  simp only [RelaxTurn,critical,he,L]

section
variable {V : Type} [Fintype V] (H : SimpleGraph V)
def μ (z : ℝ) (X : State H) := z^X.val.card / ∑ Y : State H, z^Y.val.card

theorem measure_eq (z : ℝ) : μ H z = hardCore H (fun _ => z) := by
  funext X
  simp only [μ,hardCore,weight,partition,prod_const]

def update (z : ℝ) (X Y : State H) :=
  (∑ i : V,
    let F := univ.filter (fun W : State H => eraseState H W i = eraseState H X i)
    if Y ∈ F then μ H z Y / ∑ W ∈ F, μ H z W else 0) / Fintype.card V

theorem update_eq (hz : 0 < z) : update H z = heatBath H z := by
  funext X Y
  simp only [update,measure_eq,law,heatBath,hz.ne',if_false,siteKernel,siteFiber,Fintype.card_fin]

end

def tv {S : Type} [Fintype S] (P : S → S → ℝ) (q : S → ℝ) (i : ℕ) (X : S) :=
  let u := fun r : S → ℝ => fun Y => ∑ Z, r Z * P Z Y
  let p := u^[i] (fun Z => if X = Z then (1:ℝ) else 0)
  (∑ Y, |p Y-q Y|)/2

def poincare {S : Type} [Fintype S] (P : S → S → ℝ) (q : S → ℝ) :=
  let V := fun f : S → ℝ => ∑ X, q X * (f X - ∑ Y, q Y * f Y)^2
  sInf {r : ℝ | ∃ f : S → ℝ, 0 < V f ∧
    r = (∑ X, q X * (f X * (f X - ∑ Y, P X Y * f Y)))/V f}

def exponent (n d : ℕ) (v : ℝ) :=
  (1/320)*((n:ℝ)/d)*(Real.sqrt (Real.log d)*v^(1.5:ℝ))

def lower (d : ℕ) (v z : ℝ) :=
  ∀ P : State G → State G → ℝ, (∀ X Y, 0 ≤ P X Y) → (∀ X, ∑ Y, P X Y = 1) →
    (∀ Y, ∑ X, μ G z X*P X Y = μ G z Y) →
    (∀ X Y, 0 < P X Y →
      (((X.val \ Y.val).card + (Y.val \ X.val).card : ℕ) : ℝ) ≤
        (1/20)*Real.sqrt (v/Real.log d)*((n:ℝ)/d)) →
    (∀ i, (∀ X, tv P (μ G z) i X ≤ 1/4) → exp (exponent n d v) ≤ i) ∧
    ((∀ X Y, μ G z X*P X Y = μ G z Y*P Y X) →
      poincare P (μ G z) ≤ exp (-exponent n d v))

def all_starts (d : ℕ) (s v z : ℝ) :=
  ∀ X : State G, ⌊(s-(d:ℝ)^(-0.33:ℝ))*((n:ℝ)/d)⌋₊ ≤ X.val.card →
    1-exp (-exponent n d v) ≤ tv (update G z) (μ G z) ⌈exp (exponent n d v)⌉₊ X

set_option maxHeartbeats 700000 in
theorem lower_of (v : ℝ) (hz : 0 < z) (hb : boundedSlow G d v (Real.log z)) :
    lower G d v z := by
  rw [lower,measure_eq]
  unfold boundedSlow at hb
  rw [exp_log hz] at hb
  intro P h₁ h₂ h₃ h₄
  have hh := hb P ⟨h₁,h₂⟩ (funext h₃) h₄
  unfold exponent
  rw [← neg_mul,← neg_mul]
  exact hh

set_option maxHeartbeats 700000 in
theorem starts_of (v : ℝ) (hz : 0 < z)
    (hb : ∀ X : State G, coarseSize n d s ≤ X.val.card →
      1 - exp (-(1/320)*N n d*height d v) ≤
      distAt G (exp (Real.log z)) ⌈exp ((1/320)*N n d*height d v)⌉₊ X) :
    all_starts G d s v z := by
  rw [exp_log hz] at hb
  rw [all_starts,measure_eq,update_eq G hz]
  unfold exponent
  rw [← neg_mul,← neg_mul]
  exact hb
end
end Transition.Relaxed.Native51
