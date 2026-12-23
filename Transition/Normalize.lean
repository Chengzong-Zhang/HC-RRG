import Transition.LayerStep
import Transition.Layers
import Mathlib.Tactic.LinearCombination
namespace Transition
open Real Finset
noncomputable section
open Classical
variable {V : Type} [Fintype V] (G : SimpleGraph V) (S : Finset V) (σ : Bool)

/-- a = b - j / D is fixed for the entire induction. -/
def refMass {V : Type} [Fintype V] (S : Finset V) (σ : Bool) (i : ℕ) (D a : ℝ) :=
  (Fintype.card V : ℝ)^i / i.factorial *
    exp (-(if σ then (i:ℝ)^2 else 0)/(2*D)) * (1+exp a)^S.card

theorem ref_pos [Nonempty V] (i : ℕ) (D a : ℝ) : 0 < refMass S σ i D a := by
  have hn := Fintype.card_pos (α:=V)
  have hi := Nat.factorial_pos i
  unfold refMass
  positivity

theorem ref_step (i : ℕ) {D : ℝ} (hd : 0 < D) (a η : ℝ) :
    ((i:ℝ)+1) * refMass S σ (i+1) D a *
      ((1-5*η) * exp ((if σ then (1:ℝ) else 0)/(2*D) - S.card/(8*D^2))) =
    insertBase (V:=V) σ i D η * exp (-(S.card:ℝ)/(8*D^2)) * refMass S σ i D a := by
  have he :
      exp (-(if σ then ((i:ℝ)+1)^2 else 0)/(2*D)) *
      exp ((if σ then (1:ℝ) else 0)/(2*D) - S.card/(8*D^2)) =
      exp (-(if σ then (i:ℝ) else 0)/D) * exp (-(S.card:ℝ)/(8*D^2)) *
      exp (-(if σ then (i:ℝ)^2 else 0)/(2*D)) := by
    rw [← exp_add,← exp_add,← exp_add]
    congr 1
    cases σ <;> simp only [Bool.false_eq_true,if_false,if_true] <;> field_simp
    ring
  unfold refMass insertBase
  rw [Nat.factorial_succ,Nat.cast_mul,Nat.cast_succ,pow_succ]
  have hi : ((i:ℝ)+1) ≠ 0 := by positivity
  have hf : (i.factorial:ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos i).ne'
  have ch (u : ℝ) : ((i:ℝ)+1) * (u / (((i:ℝ)+1) * i.factorial)) = u / i.factorial := by
    field_simp
    ring
  rw [← mul_assoc ((i:ℝ)+1), ← mul_assoc ((i:ℝ)+1), ch]
  linear_combination ((Fintype.card V:ℝ)^i / i.factorial * Fintype.card V * (1+exp a)^S.card * (1-5*η)) * he

theorem layer_zero (a : ℝ) (D : ℝ) :
    H G S σ 0 (exp a) = refMass S σ 0 D a := by
  have h0 : layers G S σ 0 = {∅} := by
    ext B
    simp only [layers,mem_filter,mem_univ,true_and,card_eq_zero,mem_singleton]
    exact ⟨fun h => h.1,fun h => by subst B; simp [SimpleGraph.isIndepSet_iff]⟩
  simp [H,h0,freeSites,refMass]

theorem normalized_step [Nonempty V] (i : ℕ) {D η : ℝ} (hd : 0 < D) (he : 0 ≤ 1-5*η)
    (a : ℝ) {err : ℝ}
    (bad : badMass G S σ i D η (a+((i:ℝ)+1)/D) ≤ err * refMass S σ i D a) :
    ((1-5*η) * exp ((if σ then (1:ℝ) else 0)/(2*D) - S.card/(8*D^2))) *
      (H G S σ i (exp (a+i/D)) / refMass S σ i D a - err) ≤
    H G S σ (i+1) (exp (a+((i:ℝ)+1)/D)) / refMass S σ (i+1) D a := by
  have hl := layer_step G S σ i hd he (a+((i:ℝ)+1)/D)
  rw [show a+((i:ℝ)+1)/D-1/D = a+i/D by ring] at hl
  have h0 := ref_pos S σ i D a
  have h1 := ref_pos S σ (i+1) D a
  rw [div_sub' h0.ne', ← mul_div_assoc,div_le_div_iff₀ h0 h1]
  apply le_of_mul_le_mul_left _ (by positivity : 0 < (i:ℝ)+1)
  have hk : 0 ≤ insertBase (V:=V) σ i D η * exp (-(S.card:ℝ)/(8*D^2)) := by
    unfold insertBase
    positivity
  have h2 := (mul_le_mul_of_nonneg_left
    (sub_le_sub_left bad (H G S σ i (exp (a+i/D)))) hk).trans hl
  have h3 := mul_le_mul_of_nonneg_right h2 h0.le
  have hr := ref_step S σ i hd a η
  linear_combination h3 + (H G S σ i (exp (a+i/D)) - err * refMass S σ i D a) * hr

end
end Transition
