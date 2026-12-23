import Transition.SmallActivityGreenRank
import Transition.SmallActivityGreenForest
namespace Transition.Green
open P8Hardcore Finset Real Local
noncomputable section
open Classical
set_option maxHeartbeats 850000
variable {V : Type} [Fintype V] (G : SimpleGraph V) (u σ : V → ℝ)
variable {W : Type} (A : SimpleGraph W) (e : V → W)

def Decay (m : V → V → ℝ) (K θ : ℝ) :=
  ∀ k : ℕ, ∀ a : V → ℝ, (∑ i, (∑ j, tail A e k m i j * a j)^2) ≤
    (K*θ^k)^2 * ∑ i, a i^2

theorem decay_mono {m : V → V → ℝ} {K θ τ : ℝ}
    (hK : 0 ≤ K) (hθ : 0 ≤ θ) (ht : θ ≤ τ) (h : Decay A e m K θ) :
    Decay A e m K τ := by
  intro k a
  refine (h k a).trans (mul_le_mul_of_nonneg_right ?_ (sum_nonneg fun _ _ => sq_nonneg _))
  exact pow_le_pow_left₀ (by positivity)
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hθ ht k) hK) _

theorem decay_add {m r : V → V → ℝ} {K B θ : ℝ}
    (hK : 0 ≤ K) (hB : 0 ≤ B) (hm : Decay A e m K θ) (hr : Decay A e r B θ) :
    Decay A e (fun i j => m i j + r i j) (2*(K+B)) θ := by
  intro k a
  have he (i j) : tail A e k (fun x y => m x y + r x y) i j =
      tail A e k m i j + tail A e k r i j := by unfold tail; split <;> simp
  simp_rw [he,add_mul (tail A e k m _ _),sum_add_distrib]
  have hs (x y : ℝ) : (x+y)^2 ≤ 2*(x^2+y^2) := by linarith only [sq_nonneg (x-y)]
  refine (sum_le_sum fun i _ => hs _ _).trans ?_
  rw [← mul_sum,sum_add_distrib]
  refine (mul_le_mul_of_nonneg_left (add_le_add (hm k a) (hr k a))
    (by norm_num : (0:ℝ) ≤ 2)).trans ?_
  rw [← add_mul,← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (sum_nonneg fun _ _ => sq_nonneg _)
  simp only [mul_pow,← add_mul,← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
  nlinarith [mul_nonneg hK hB]

def responseVector (m : V → V → ℝ) (c : V) (i : V) :=
  (if i = c then (1:ℝ) else 0) + ∑ j, m i j * (if G.Adj c j then 1 else 0)

theorem response_decay {d : ℕ} (hd : DegreeLE G d)
    (he : ∀ i j, G.Adj i j → A.Adj (e i) (e j))
    {m : V → V → ℝ} {K θ : ℝ} (hθ : 0 < θ) (hθ' : θ ≤ 1)
    (hm : Decay A e m K θ) (c : V) (k : ℕ) :
    tailSq A e (e c) (responseVector G m c) k ≤
      (2+2*(K/θ)^2*d)*(θ^k)^2 := by
  let b (j : V) : ℝ := if G.Adj c j then 1 else 0
  let p (i : V) : ℝ := if i = c then θ^k else 0
  let r (i : V) := ∑ j, tail A e (k-1) m i j * b j
  have hb : (∑ j, b j^2) ≤ (d:ℝ) := by
    have hh := hd c
    have heq : ((univ.filter (G.Adj c)) : Set V) = G.neighborSet c := by ext; simp
    rw [← heq,Set.ncard_coe_Finset] at hh
    simpa [b,ite_pow,← sum_filter] using (Nat.cast_le.mpr hh :
      ((univ.filter (G.Adj c)).card:ℝ) ≤ d)
  have hp : (∑ i, p i^2) = (θ^k)^2 := by simp [p,ite_pow]
  have hr : (∑ i, r i^2) ≤ (K/θ)^2*(θ^k)^2*d := by
    refine (hm (k-1) b).trans (mul_le_mul ?_ hb
      (sum_nonneg fun _ _ => sq_nonneg _) (by positivity))
    rw [mul_pow]
    have hh : θ^(k-1) ≤ θ^k/θ := by
      rw [le_div_iff₀ hθ,← pow_succ]
      exact pow_le_pow_of_le_one hθ.le hθ' (by omega)
    have hsq := pow_le_pow_left₀ (by positivity) hh 2
    rw [div_pow] at hsq
    exact (mul_le_mul_of_nonneg_left hsq (sq_nonneg K)).trans_eq (by ring)
  have hq (i : V) (hi : Far A k (e i) (e c)) :
      responseVector G m c i = p i+r i := by
    unfold responseVector p r
    congr 1
    · by_cases hic : i = c
      · subst i
        have hk := hi .nil
        change k ≤ 0 at hk
        simp [Nat.eq_zero_of_le_zero hk]
      simp [hic]
    refine sum_congr rfl fun j _ => ?_
    by_cases hj : G.Adj c j
    · have hf : Far A (k-1) (e i) (e j) := by
        intro q
        have hx := hi (q.append (.cons (he j c hj.symm) .nil))
        simp only [SimpleGraph.Walk.length_append,SimpleGraph.Walk.length_cons,
          SimpleGraph.Walk.length_nil] at hx
        omega
      simp [tail,hf,b]
    simp [hj,b]
  refine le_trans (b:=∑ i, 2*(p i^2+r i^2)) (sum_le_sum fun i _ => ?_) ?_
  · by_cases hi : Far A k (e i) (e c)
    · rw [if_pos hi,hq i hi]
      linarith only [sq_nonneg (p i-r i)]
    rw [if_neg hi]
    positivity
  rw [← mul_sum,sum_add_distrib,hp]
  linarith only [hr]
end
end Transition.Green
#print axioms Transition.Green.response_decay