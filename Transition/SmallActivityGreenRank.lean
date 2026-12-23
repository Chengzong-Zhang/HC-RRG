import Transition.SmallActivityGreenDistance
namespace Transition.Green
open P8Hardcore Finset Real Local
noncomputable section
open Classical
set_option maxHeartbeats 850000
variable {V : Type} [Fintype V] (G : SimpleGraph V) (u σ : V → ℝ)
variable {W : Type} (A : SimpleGraph W) (e : V → W)

omit [Fintype V] in
theorem far_split {k : ℕ} {x y : W} (h : Far A k x y) (c : W) :
    Far A (k/2) x c ∨ Far A (k/2) y c := by
  by_contra! hn
  obtain ⟨h₁,h₂⟩ := hn
  unfold Far at h₁ h₂
  push_neg at h₁ h₂
  obtain ⟨p,hp⟩ := h₁
  obtain ⟨q,hq⟩ := h₂
  have hs := h (p.append q.reverse)
  rw [SimpleGraph.Walk.length_append,SimpleGraph.Walk.length_reverse] at hs
  omega

def tailSq (c : W) (v : V → ℝ) (k : ℕ) :=
  ∑ i, if Far A k (e i) c then (v i)^2 else 0

theorem tail_zero (c : W) (v : V → ℝ) :
    tailSq A e c v 0 = ∑ i, v i ^ 2 := by simp [tailSq,Far]

theorem square_rank (v : V → ℝ) (c : W) (k : ℕ) :
    (∑ i, ∑ j, (if Far A k (e i) (e j) then v i*v j else 0)^2) ≤
      2*tailSq A e c v (k/2) * ∑ i, v i ^ 2 := by
  let r (i : V) := if Far A (k/2) (e i) c then v i ^ 2 else 0
  have hr (i) : 0 ≤ r i := by unfold r; split <;> positivity
  have he : 2*tailSq A e c v (k/2) * (∑ i, v i ^ 2) =
      ∑ i, ∑ j, (r i*(v j)^2 + (v i)^2*r j) := by
    change 2*(∑ i, r i) * _ = _
    simp only [sum_add_distrib,← mul_sum,← sum_mul]
    ring
  rw [he]
  refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
  have h1 := mul_nonneg (hr i) (sq_nonneg (v j))
  have h2 := mul_nonneg (sq_nonneg (v i)) (hr j)
  by_cases hf : Far A k (e i) (e j)
  · rw [if_pos hf,mul_pow]
    rcases far_split A hf c with hi|hj
    · rw [show r i = v i^2 from if_pos hi]
      exact le_add_of_nonneg_right h2
    · rw [show r j = v j^2 from if_pos hj]
      exact le_add_of_nonneg_left h1
  rw [if_neg hf,zero_pow (by norm_num : 2 ≠ 0)]
  exact add_nonneg h1 h2

theorem rank_bound (v : V → ℝ) (c : W) {D θ : ℝ}
    (hθ : 0 < θ) (hθ' : θ ≤ 1)
    (ht : ∀ k : ℕ, tailSq A e c v k ≤ D * (θ^k)^2)
    (k : ℕ) (a : V → ℝ) :
    (∑ i, (∑ j, (if Far A k (e i) (e j) then v i*v j else 0) * a j)^2) ≤
      (2*D/θ*(√θ)^k)^2 * ∑ i, a i^2 := by
  have h0 := ht 0
  rw [tail_zero,pow_zero,one_pow,mul_one] at h0
  have hD : 0 ≤ D := (sum_nonneg fun i _ => sq_nonneg _).trans h0
  have hε : (θ^(k/2))^2 ≤ θ^k/θ^2 := by
    rw [le_div_iff₀ (by positivity : 0 < θ^2),← pow_mul,← pow_add]
    exact pow_le_pow_of_le_one hθ.le hθ' (by omega)
  refine (sum_le_sum (s:=univ) fun i _ =>
    sum_mul_sq_le_sq_mul_sq univ
      (fun j => if Far A k (e i) (e j) then v i*v j else 0) a).trans ?_
  rw [← sum_mul]
  refine mul_le_mul_of_nonneg_right ((square_rank A e v c k).trans ?_)
    (sum_nonneg fun _ _ => sq_nonneg _)
  have hh := (ht (k/2)).trans (mul_le_mul_of_nonneg_left hε hD)
  refine (mul_le_mul (mul_le_mul_of_nonneg_left hh (by norm_num : (0:ℝ) ≤ 2))
    h0 (sum_nonneg fun _ _ => sq_nonneg _) (by positivity)).trans ?_
  rw [mul_pow (_ / _),← pow_mul,mul_comm k, pow_mul,sq_sqrt hθ.le]
  field_simp
  apply div_le_div_of_nonneg_right _ (sq_nonneg θ)
  linarith only [mul_nonneg (sq_nonneg D) (pow_nonneg hθ.le k)]
end
end Transition.Green
#print axioms Transition.Green.rank_bound