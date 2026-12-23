import Transition.SmallActivityGreenPoisson
namespace Transition.Green
open P8Hardcore Finset Real Local
noncomputable section
open Classical
set_option maxHeartbeats 850000
variable {V : Type} [Fintype V] (G : SimpleGraph V) (u σ : V → ℝ)

section
variable {W : Type} (A : SimpleGraph W) (k : ℕ)

def Far (x y : W) : Prop := ∀ p : A.Walk x y, k ≤ p.length

theorem far_symm {x y : W} (h : Far A k x y) : Far A k y x :=
  fun p => by simpa only [SimpleGraph.Walk.length_reverse] using h p.reverse

theorem meets (x y : W) : ∃ t : ℕ, k ≤ t ∨ ∃ p : A.Walk x y, p.length ≤ t :=
  ⟨k,Or.inl le_rfl⟩

def cutoff (x y : W) := Nat.find (meets A k x y)

theorem cutoff_self (x : W) : cutoff A k x x = 0 :=
  Nat.eq_zero_of_le_zero (Nat.find_min' (meets A k x x) (Or.inr ⟨.nil,le_rfl⟩))

theorem cutoff_adj (x y z : W) (h : A.Adj x y) :
    cutoff A k x z ≤ cutoff A k y z + 1 := by
  refine Nat.find_min' (meets A k x z) ?_
  rcases Nat.find_spec (meets A k y z) with hk|⟨p,hp⟩
  · exact Or.inl (Nat.le_succ_of_le hk)
  exact Or.inr ⟨.cons h p,Nat.succ_le_succ hp⟩

theorem cutoff_far (x y : W) (h : Far A k x y) : cutoff A k x y = k := by
  apply Nat.le_antisymm (Nat.find_min' (meets A k x y) (Or.inl le_rfl))
  rcases Nat.find_spec (meets A k x y) with hk|⟨p,hp⟩
  · exact hk
  exact (h p).trans hp

def expWeight (η : ℝ) (x y : W) := (1+η) ^ cutoff A k x y

theorem expWeight_adj {η : ℝ} (hη : 0 ≤ η) (x y z : W) (h : A.Adj x y) :
    expWeight A k η x z ≤ (1+η)* expWeight A k η y z := by
  unfold expWeight
  rw [← pow_succ']
  exact pow_le_pow_right₀ (by linarith) (cutoff_adj A k x y z h)
end

def bil (M : V → V → ℝ) (a b : V → ℝ) := ∑ i, ∑ z, a i * b z * M i z

def bounded (M : V → V → ℝ) (C : ℝ) :=
  ∀ a : V → ℝ, (∀ i, 0 ≤ a i) → bil M a a ≤ C * ∑ i, a i^2

theorem bil_symm (M : V → V → ℝ) (hs : ∀ i j, M i j = M j i)
    (a b : V → ℝ) : bil M a b = bil M b a := by
  unfold bil
  rw [sum_comm]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by rw [hs j i,mul_comm (a j)]

theorem bil_nonneg (M : V → V → ℝ) (hp : ∀ i j, 0 ≤ M i j)
    (a b : V → ℝ) (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 ≤ b i) :
    0 ≤ bil M a b :=
  sum_nonneg fun i _ => sum_nonneg fun j _ => mul_nonneg (mul_nonneg (ha i) (hb j)) (hp i j)

theorem bil_mixed (M : V → V → ℝ) (hp : ∀ i j, 0 ≤ M i j)
    (hs : ∀ i j, M i j = M j i) {K : ℝ} (hK : 0 ≤ K) (hm : bounded M K)
    (a b : V → ℝ) (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 ≤ b i) :
    bil M a b ≤ K * ((∑ i, a i ^ 2) + ∑ i, b i ^ 2) := by
  have hh := hm (fun i => a i + b i) (fun i => add_nonneg (ha i) (hb i))
  have he : bil M (fun i => a i + b i) (fun i => a i + b i) =
      bil M a a + bil M b b + bil M a b + bil M b a := by
    simp only [bil,← sum_add_distrib]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring
  rw [he,bil_symm M hs b a] at hh
  have hc : (∑ i, (a i+b i)^2) ≤ 2 * ((∑ i, a i ^ 2) + ∑ i, b i ^ 2) := by
    rw [← sum_add_distrib,mul_sum]
    exact sum_le_sum fun i _ => by linarith only [sq_nonneg (a i-b i)]
  linarith only [hh,mul_le_mul_of_nonneg_left hc hK,bil_nonneg M hp a a ha ha,bil_nonneg M hp b b hb hb]

theorem matrix_norm (M : V → V → ℝ) (hp : ∀ i j, 0 ≤ M i j)
    (hs : ∀ i j, M i j = M j i) {K : ℝ} (hK : 0 < K) (hm : bounded M K)
    (a : V → ℝ) :
    (∑ i, (∑ j, M i j * a j)^2) ≤ (2*K)^2 * ∑ i, a i^2 := by
  let b (i) := |a i|
  let c (i) := ∑ j, M i j * b j
  have hb (i) : 0 ≤ b i := abs_nonneg _
  have hc (i) : 0 ≤ c i := sum_nonneg fun j _ => mul_nonneg (hp i j) (hb j)
  have h1 : (∑ i, (∑ j, M i j * a j)^2) ≤ ∑ i, c i^2 := by
    refine sum_le_sum fun i _ => ?_
    rw [← sq_abs]
    apply pow_le_pow_left₀ (abs_nonneg _)
    exact (abs_sum_le_sum_abs _ _).trans_eq (sum_congr rfl fun j _ => by
      rw [abs_mul,abs_of_nonneg (hp i j)])
  let v (i) := 2*K*b i
  have hh := bil_mixed M hp hs hK.le hm c v hc (fun i => mul_nonneg (by positivity) (hb i))
  have he : bil M c v = 2*K*∑ i, c i^2 := by
    rw [bil,mul_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [sq]
    conv_rhs => rhs;rhs;unfold c
    rw [mul_sum,mul_sum]
    exact sum_congr rfl fun j _ => by unfold v;ring
  have hv : (∑ i, v i ^ 2) = (2*K)^2 * ∑ i, a i^2 := by simp only [v,b,mul_pow,sq_abs,mul_sum]
  rw [he,hv] at hh
  exact h1.trans (le_of_mul_le_mul_left (by linarith only [hh]) hK)
end
end Transition.Green
#print axioms Transition.Green.matrix_norm