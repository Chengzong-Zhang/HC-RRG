import Transition.EscapeScore
import Transition.EscapeExposureTail

namespace Transition.EscapeMarks
noncomputable section
open Real Finset Classical Vacancy
variable {n d : ℕ}

abbrev Pigment (d : ℕ) := Option (Fin (d+1))
abbrev Test (d : ℕ) := Option (Pigment d)
def K (d : ℕ) := ⌊0.001*L d⌋₊

def cut : Test d → ℝ
  | none => -1
  | some none => 3
  | some (some _) => 0

def coeff (D : Test d) : Pigment d → ℝ
  | none => 0
  | some i => if i.val < K d then
      match D with
      | none => 0
      | some none => 1/((i.val:ℝ)+1)
      | some (some k) => if i = k then 1 else 0
    else 0

def loss (θ : ℝ) (c : Pigment d) := if c = some 0 then 1-θ else 1

def pigment (B : Finset (Fin n)) (p : Pairing n d) (u : Fin n) : Pigment d :=
  some ⟨hitsB B p u,Nat.lt_succ_of_le (by
    simpa using (card_filter_le univ (fun j : Fin d => (p.val (u,j)).1 ∈ B)))⟩

def stars (S : Finset (Fin n)) (f : Fin n → Pigment d) (D : Test d) (θ : ℝ) :=
  (∑ u ∈ S, loss θ (f u)*coeff D (f u))/N n d - cut D

theorem pigment_exposure (S B : Finset (Fin n)) (p : Pairing n d)
    (q : ExposureAndIndependent S B true p) :
    pigment B q.val = pigment B p := by
  funext u
  exact congrArg some (Fin.ext (hitsB_exposure S B p q u))

theorem cut_bounds (D : Test d) : -1 ≤ cut D ∧ cut D ≤ 3 := by
  rcases D with _ | (_ | k) <;> norm_num [cut]

theorem coeff_bounds (D : Test d) (c : Pigment d) :
    0 ≤ coeff D c ∧ coeff D c ≤ markFlag (· ≠ none) c := by
  rcases c with _ | i
  · simp [coeff,markFlag]
  have hi : 1/((i.val:ℝ)+1) ≤ 1 := div_le_self zero_le_one (by simp)
  rcases D with _ | (_ | k) <;> simp only [coeff,markFlag,ne_eq,reduceCtorEq,not_false_eq_true,
    if_true] <;> split_ifs <;> constructor <;> first | assumption | positivity | norm_num

theorem loss_bounds {θ : ℝ} (hθ : 0 ≤ θ) (hθ' : θ ≤ 1) (c : Pigment d) :
    0 ≤ loss θ c ∧ loss θ c ≤ 1 := by
  unfold loss
  split <;> constructor <;> linarith

theorem weighted_coeff {θ : ℝ} (hθ : 0 ≤ θ) (hθ' : θ ≤ 1) (D : Test d) (c : Pigment d) :
    0 ≤ loss θ c*coeff D c ∧ loss θ c*coeff D c ≤ 1 := by
  obtain ⟨ha,ha'⟩ := loss_bounds hθ hθ' c
  obtain ⟨hf,hf'⟩ := coeff_bounds D c
  have ht : markFlag (· ≠ none) c ≤ 1 := by unfold markFlag; split <;> norm_num
  exact ⟨mul_nonneg ha hf,(mul_le_of_le_one_left hf ha').trans (hf'.trans ht)⟩

theorem loss_mean (p : Pigment d → ℝ) (hp : P8Hardcore.IsProbability p) (θ : ℝ) :
    expectation p (loss θ) = 1-θ*p (some 0) := by
  have he (c : Pigment d) : p c*loss θ c = p c-(if c=some 0 then θ*p c else 0) := by
    unfold loss; split <;> ring
  unfold expectation
  rw [sum_congr rfl (fun c _ => he c),sum_sub_distrib,hp.2]
  simp

theorem loss_second (p : Pigment d → ℝ) (hp : P8Hardcore.IsProbability p) (θ : ℝ) :
    expectation p (fun c => loss θ c^2) = 1-(2*θ-θ^2)*p (some 0) := by
  refine Eq.trans ?_ (loss_mean p hp (2*θ-θ^2))
  apply congrArg (expectation p)
  funext c
  unfold loss; split <;> ring

theorem score_second_bound (p : Pigment d → ℝ) (hp : P8Hardcore.IsProbability p)
    (D : Test d) {θ : ℝ} (hθ : 0 ≤ θ) (hθ' : θ ≤ 21/41)
    (hL : 1 ≤ L d) (hp₀ : p (some 0) ≤ 0.001)
    (hdp : (d:ℝ)*p (some 0) ≤ 2.01*L d)
    (hmark : (d:ℝ)*expectation p (markFlag (· ≠ none)) ≤ 4*L d) :
    expectation (C:=Fin d → Pigment d) (colorWeight p)
      (fun x => score (loss θ) (coeff D) (cut D) x ^ 2) ≤
        ((1-θ*p (some 0))^d) ^ 2 * exp (0.53*L d) * scoreVar (L d) := by
  have hθ₁ : θ ≤ 1 := by linarith
  have ha := loss_bounds (d:=d) hθ hθ₁
  have h₀ := hp.1 (some 0)
  have h₂ : 0.5 ≤ expectation p (fun c => loss θ c^2) := by
    rw [loss_second p hp]
    have hx : 2*θ-θ^2 ≤ 1 := by nlinarith [sq_nonneg (θ-1)]
    linarith only [mul_le_mul_of_nonneg_right hx h₀,hp₀]
  refine (score_upper p (loss θ) (coeff D) (cut D) (· ≠ none) hp
    (fun c => (ha c).1) (fun c => (ha c).2) (fun c => (coeff_bounds D c).2)
    (cut_bounds D).1 hL hmark h₂).trans ?_
  rw [loss_second p hp]
  apply mul_le_mul_of_nonneg_right _ (by unfold scoreVar; positivity)
  have hs := insertion_second_ratio d (p (some 0)) θ h₀ hp₀ hθ hθ' hdp
  have hb : 0 < 1-θ*p (some 0) := by linarith [mul_le_mul_of_nonneg_right hθ₁ h₀]
  rw [div_pow,← pow_mul,mul_comm (2:ℕ),pow_mul,div_le_iff₀ (by positivity),mul_comm (exp _)] at hs
  exact hs

end
end Transition.EscapeMarks
#print axioms Transition.EscapeMarks.score_second_bound
