import Transition.Cut
import Transition.Implications
namespace Transition
open Real Filter P8Hardcore
noncomputable section
open Classical
variable {S : Type} [Fintype S] {μ : S → ℝ} {P : S → S → ℝ}

/-- The thin inner boundary is defined without referring to a kernel. -/
def inner (R : S → S → Prop) (A : S → Prop) (x : S) : Prop :=
  A x ∧ ∃ y, R x y ∧ ¬ A y

def mass (μ : S → ℝ) (A : S → Prop) := mean μ fun x => if A x then 1 else 0

theorem exit_inner (hp : IsProbability μ) (hk : IsKernel P) {R : S → S → Prop}
    (hr : ∀ x y, 0 < P x y → R x y) (A : S → Prop) :
    Exit μ P (fun x => if A x then 1 else 0) 1 ≤ mass μ (inner R A) := by
  unfold Exit mass mean
  rw [Function.iterate_one]
  refine Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left ?_ (hp.1 x)
  dsimp only
  by_cases ha : A x
  · rw [if_pos ha,one_mul]
    by_cases hb : inner R A x
    · rw [if_pos hb]
      exact sub_le_self _ (Finset.sum_nonneg fun y _ =>
        mul_nonneg (hk.1 x y) (by dsimp only; split <;> norm_num))
    · have he : step P (fun y => if A y then 1 else 0) x = 1 := by
        refine Eq.trans ?_ (hk.2 x)
        apply Finset.sum_congr rfl
        intro y _
        rcases (hk.1 x y).eq_or_lt with he|he
        · simp [← he]
        · have hy : A y := Classical.byContradiction fun hn => hb ⟨ha,y,hr x y he,hn⟩
          simp [hy]
      rw [if_neg hb,he,sub_self]
  · simp [ha,inner]

def ThinCut (μ : S → ℝ) (R : S → S → Prop) (T : ℝ) : Prop :=
  ∃ A : S → Prop, 0 < mass μ A ∧ mass μ A ≤ 1/2 ∧
    mass μ (inner R A) ≤ (exp (-T)/4)*mass μ A

theorem thin_cut_slow (hp : IsProbability μ) (hk : IsKernel P) (hs : evolve P μ = μ)
    {R : S → S → Prop} (hr : ∀ x y, 0 < P x y → R x y)
    {T : ℝ} (hc : ThinCut μ R T) :
    (∀ t, Hit μ P (1/4) t → exp T ≤ t) ∧
      (IsReversible μ P → spectralGap μ P ≤ exp (-T)) := by
  obtain ⟨A,hA,hsmall,hboundary⟩ := hc
  have hf (x) : (if A x then (1:ℝ) else 0) = 0 ∨ (if A x then (1:ℝ) else 0) = 1 := by
    split <;> simp
  have flow := (exit_inner hp hk hr A).trans hboundary
  constructor
  · intro t ht
    have h := slow_of_exit hp hk hs hf hA hsmall flow t ht
    rw [Real.exp_neg] at h
    have h1 := mul_le_mul_of_nonneg_right h (exp_pos T).le
    have he : t * ((exp T)⁻¹/4) * exp T = (t:ℝ)/4 := by field_simp; ring
    rw [he] at h1
    linarith
  · intro _
    exact (gap_of_exit hp hk hs hf hA hsmall (by positivity) flow).trans
      (by linarith [exp_pos (-T)])

def StripInput : Prop := ∃ K c c' : ℝ, 0 < K ∧ 0 < c ∧ 0 < c' ∧
  ∀ᶠ d : ℕ in atTop, WithHighProbabilityDegree d fun n G =>
    ∀ s b₁, Scale d s → Turn d s b₁ →
    ∀ v : ℝ, K * width d ≤ v → v ≤ 0.01/L d → ∀ b : ℝ, b₁ + v ≤ b →
    IsProbability (law G (exp b)) ∧ ThinCut (law G (exp b)) (fun X Y =>
      (((X.val \ Y.val).card + (Y.val \ X.val).card : ℕ) : ℝ) ≤
        c' * Real.sqrt (v/L d) * N n d) (c * N n d * height d v)

set_option maxHeartbeats 350000 in
/-- Uses a single high probability event for both conclusions; the graph
strip can depend on b and v but is uniform over every allowed kernel. -/
theorem slow_of_strip (strip : StripInput) (rate : Theorem192)
    (powerLaw : ThreeHalves) : Theorem13 := by
  obtain ⟨K,c,c',hk,hc,hc',hstrip⟩ := strip
  obtain ⟨hθ,_,_,_,_,_,η,hη,hmatch⟩ := rate
  refine ⟨hθ,powerLaw,K,c,c',hk,hc,hc',η,hη,?_⟩
  filter_upwards [hstrip,hmatch] with d hS hm
  obtain ⟨τ,hτ,hr⟩ := hm
  refine ⟨τ,hτ,whp_pair hS hr ?_⟩
  intro n hn G hA hB s b₁ hs hb
  refine ⟨?_,(hB s b₁ hs hb).1⟩
  intro v hv hu b h P hp hstat hstep
  obtain ⟨hprob,hcut⟩ := hA s b₁ hs hb v hv hu b h
  simpa only [neg_mul] using thin_cut_slow hprob hp hstat hstep hcut
end
end Transition
