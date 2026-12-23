import P8Hardcore.Mixing
namespace Transition.ExitPath
open P8Hardcore Finset
noncomputable section
open Classical
variable {A B : Type*} [Fintype A] [Fintype B]

/-- Expectation on complete finite trajectories including the prescribed initial state. -/
def pay (P : A → A → ℝ) : (n : ℕ) → A → ((Fin (n+1) → A) → ℝ) → ℝ
  | 0, x, f => f (fun _ => x)
  | n+1, x, f => ∑ y, P x y * pay P n y (fun w => f (Fin.cons x w))

def leave (P : A → A → ℝ) (E : A → Prop) (n : ℕ) (x : A) :=
  pay P n x (fun w => if ∃ i, ¬ E (w i) then 1 else 0)

def mass (μ : A → ℝ) (E : A → Prop) : ℝ := ∑ x, if E x then μ x else 0

def given (μ : A → ℝ) (E : A → Prop) (x : A) :=
  if E x then μ x / mass μ E else 0

variable {P : A → A → ℝ} {Q : B → B → ℝ}

theorem pay_one (hp : IsKernel P) (n : ℕ) (x : A) : pay P n x (fun _ => 1) = 1 := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih => rw [pay]; simp only [ih,mul_one,hp.2]

theorem pay_bounds (hp : IsKernel P) (n : ℕ) (x : A) (f : (Fin (n+1) → A) → ℝ)
    (h : ∀ w, 0 ≤ f w ∧ f w ≤ 1) : 0 ≤ pay P n x f ∧ pay P n x f ≤ 1 := by
  induction n generalizing x with
  | zero => exact h _
  | succ n ih =>
    rw [pay]
    constructor
    · exact sum_nonneg fun y _ => mul_nonneg (hp.1 x y) (ih y _ (fun w => h (Fin.cons x w))).1
    · exact (sum_le_sum fun y _ => mul_le_of_le_one_right (hp.1 x y)
        (ih y _ (fun w => h (Fin.cons x w))).2).trans_eq (hp.2 x)

theorem leave_bounds (hp : IsKernel P) (E : A → Prop) (n : ℕ) (x : A) :
    0 ≤ leave P E n x ∧ leave P E n x ≤ 1 :=
  pay_bounds hp n x _ (fun _ => by split <;> simp)

theorem leave_succ (E : A → Prop) (n : ℕ) {x : A} (hx : E x) :
    leave P E (n+1) x = step P (leave P E n) x := by
  have he (w : Fin (n+1) → A) :
      (∃ i, ¬ E ((Fin.cons x w : Fin (n+2) → A) i)) ↔ ∃ i, ¬ E (w i) := by
    constructor
    · rintro ⟨i,hi⟩
      cases i using Fin.cases with
      | zero => exact False.elim (hi (by simpa using hx))
      | succ i => exact ⟨i,by simpa using hi⟩
    · rintro ⟨i,hi⟩
      exact ⟨i.succ,by simpa using hi⟩
  rw [leave,pay]
  simp only [he,step,leave]

/-- A one-step projection identity for every test function gives the whole path marginal. -/
theorem marginal (f : A → B)
    (hm : ∀ x (g : B → ℝ), step P (g ∘ f) x = step Q g (f x))
    (n : ℕ) (x : A) (F : (Fin (n+1) → B) → ℝ) :
    pay P n x (fun w => F (f ∘ w)) = pay Q n (f x) F := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    rw [pay,pay]
    have he (w : Fin (n+1) → A) : f ∘ Fin.cons x w = Fin.cons (f x) (f ∘ w) := by
      funext i
      cases i using Fin.cases <;> simp
    simp only [he]
    let H := fun w : Fin (n+1) → B => F (Fin.cons (f x) w)
    refine Eq.trans ?_ (hm x (fun y => pay Q n y H))
    exact sum_congr rfl fun y _ => congrArg (P x y * ·) (ih y H)

/-- A support constraint on every positive transition propagates to all finite paths. -/
theorem pay_le (hp : IsKernel P) (R : A → Prop)
    (hR : ∀ x y, R x → 0 < P x y → R y) (n : ℕ) (x : A) (hx : R x)
    (F H : (Fin (n+1) → A) → ℝ) (hle : ∀ w, (∀ i, R (w i)) → F w ≤ H w) :
    pay P n x F ≤ pay P n x H := by
  induction n generalizing x with
  | zero => exact hle _ (fun _ => hx)
  | succ n ih =>
    rw [pay,pay]
    refine sum_le_sum fun y _ => ?_
    rcases (hp.1 x y).eq_or_lt with he|he
    · simp only [← he,zero_mul,le_refl]
    refine mul_le_mul_of_nonneg_left (ih y (hR x y hx he) _ _ ?_) he.le
    intro w hw
    apply hle
    intro i
    cases i using Fin.cases with
    | zero => simpa using hx
    | succ i => simpa using hw i
end
end Transition.ExitPath
