import Transition.SmallActivityPrune
namespace Transition.Local
open P8Hardcore Finset
noncomputable section
open Classical
set_option maxHeartbeats 650000
variable {V : Type} [Fintype V] (G : SimpleGraph V) (u : V → ℝ) (i j : V)
  {S : Finset V}

def spin (X : State G) : ℝ := if i ∈ X.val then 1 else 0

def prob := mean (hardCore G u) (spin G i)

def theta := u i / (1+u i)

theorem hc_prob (hu : ∀ k, 0 ≤ u k) : IsProbability (hardCore G u) :=
  ⟨fun X => div_nonneg (prod_nonneg fun k _ => hu k) (partition_pos G u hu).le,
    hardCore_sum G u hu⟩

theorem prob_nonneg (hu : ∀ k, 0 ≤ u k) : 0 ≤ prob G u i := by
  unfold prob mean
  exact sum_nonneg fun X _ => mul_nonneg ((hc_prob G u hu).1 X) (by unfold spin; split <;> norm_num)

theorem raw_normal (hu : ∀ k, 0 ≤ u k) (f : State G → ℝ) :
    raw G u f = partition G u * mean (hardCore G u) f := by
  unfold raw mean
  rw [mul_sum]
  refine sum_congr rfl fun X _ => ?_
  unfold hardCore
  rw [← mul_assoc,mul_div_cancel₀ _ (partition_pos G u hu).ne']

theorem prob_le (hu : ∀ k, 0 ≤ u k) : prob G u i ≤ u i * (1-prob G u i) := by
  have h : raw G u (spin G i) ≤ u i * raw G u (fun X => 1 - spin G i X) := by
    rw [raw_site G u i,raw_site G u i]
    unfold baseSum
    rw [mul_sum]
    apply sum_le_sum
    intro X hx
    have hi := (mem_filter.mp hx).2
    by_cases ha : Available G X i
    · simp [ha,spin,insertState,hi,mul_comm]
    · have hx' : 0 ≤ weight G u X := prod_nonneg fun k _ => hu k
      simpa [ha,spin,hi] using mul_nonneg (hu i) hx'
  have hm : mean (hardCore G u) (fun X => 1 - spin G i X) = 1 - prob G u i := by
    simp only [mean,mul_sub,mul_one,sum_sub_distrib,hardCore_sum G u hu,prob]
  rw [raw_normal G u hu,raw_normal G u hu,hm,mul_left_comm (u i)] at h
  exact le_of_mul_le_mul_left h (partition_pos G u hu)

theorem vacancy (hu : ∀ k, 0 ≤ u k) : 0 < 1-prob G u i := by
  by_contra! hn
  have h := (prob_le G u i hu).trans (mul_nonpos_of_nonneg_of_nonpos (hu i) hn)
  linarith

theorem leaf_mean (hl : Leaf G S i j) (hu : ∀ k, 0 ≤ u k) (hs : Supported u S)
    (f g : State G → ℝ)
    (ha : ∀ X : State G, X.val ⊆ S → ∀ h : Available G X i,
      f X + u i * f (insertState G X i h) = (1+u i) * g X)
    (hb : ∀ X : State G, X.val ⊆ S → i ∉ X.val → j ∈ X.val → f X = g X) :
    mean (hardCore G u) f = mean (hardCore G (prune u i j)) g := by
  have e := leaf_raw G u i j hl hu hs (fun _ => 1) (fun _ => 1)
    (by intros; ring) (by intros; rfl)
  simp only [raw,mul_one] at e
  change partition G u = (1+u i)*partition G (prune u i j) at e
  have h := leaf_raw G u i j hl hu hs f g ha hb
  rw [raw_normal G u hu,raw_normal G _ (prune_nonneg u i j hu),← mul_assoc,← e] at h
  exact mul_left_cancel₀ (partition_pos G u hu).ne' h

theorem leaf_other (hl : Leaf G S i j) (hu : ∀ k, 0 ≤ u k) (hs : Supported u S)
    {k : V} (hk : k ≠ i) : prob G u k = prob G (prune u i j) k := by
  apply leaf_mean G u i j hl hu hs _ _ _ (by intros; rfl)
  intro X _ h
  simp only [spin,insertState,mem_insert,hk,false_or]
  ring

theorem leaf_prob (hl : Leaf G S i j) (hu : ∀ k, 0 ≤ u k) (hs : Supported u S) :
    prob G u i = theta u i * (1 - prob G (prune u i j) j) := by
  let v := prune u i j
  have h : prob G u i = mean (hardCore G v) (fun X => theta u i * (1-spin G j X)) := by
    apply leaf_mean G u i j hl hu hs
    · intro X hx ha
      have hj := (leaf_available G i j hl X ha.1 hx).mp ha
      simp [spin,insertState,ha.1,hj,theta,mul_div_cancel₀ _ (by linarith [hu i] : 1+u i ≠ 0)]
    · intro X _ hi hj
      simp [spin,hi,hj]
  rw [h]
  simp only [mean,mul_left_comm (hardCore G v _) (theta u i),← mul_sum,mul_sub,mul_one,
    sum_sub_distrib,← sum_mul,hardCore_sum G v (prune_nonneg u i j hu),one_mul]
  rfl
def shifted (b : V → ℝ) (k : V) := b k - if k = j then theta u i * b i else 0

def linear (b : V → ℝ) (X : State G) := ∑ k ∈ X.val, b k

omit [Fintype V] in
theorem linear_shift (b : V → ℝ) (X : State G) :
    linear G (shifted u i j b) X = linear G b X - spin G j X * theta u i * b i := by
  unfold linear shifted spin
  rw [sum_sub_distrib,sum_ite_eq']
  split <;> simp

theorem leaf_square (hl : Leaf G S i j) (hu : ∀ k, 0 ≤ u k) (hs : Supported u S)
    (b : V → ℝ) (a : ℝ) :
    mean (hardCore G u) (fun X => (linear G b X - (a + theta u i * b i))^2) =
      mean (hardCore G (prune u i j)) (fun X => (linear G (shifted u i j b) X - a)^2)
      + prob G u i * (1 - theta u i) * (b i)^2 := by
  let v := prune u i j
  let D := theta u i * (1 - theta u i) * (b i)^2
  let r X := (linear G (shifted u i j b) X - a)^2
  have he : mean (hardCore G v) (fun X => r X + (1-spin G j X)*D) =
      mean (hardCore G v) r + prob G u i * (1 - theta u i) * (b i)^2 := by
    have hf : mean (hardCore G v) (fun X => r X + (1-spin G j X)*D) =
        mean (hardCore G v) r + (1 - prob G v j)*D := by
      unfold mean prob
      simp only [mean,mul_add,sum_add_distrib,← mul_assoc,← sum_mul,mul_sub,mul_one,
        sum_sub_distrib,hardCore_sum G v (prune_nonneg u i j hu)]
    rw [hf,leaf_prob G u i j hl hu hs]
    dsimp [D,v]; ring
  refine Eq.trans ?_ he
  apply leaf_mean G u i j hl hu hs
  · intro X hx hv
    have hj := (leaf_available G i j hl X hv.1 hx).mp hv
    have he' : linear G b (insertState G X i hv) = b i + linear G b X :=
      sum_insert hv.1
    have hp : 0 < 1+u i := by linarith [hu i]
    simp only [he',r,linear_shift,D,spin,if_neg hj,theta]
    field_simp
    ring
  · intro X _ _ hj
    simp only [r,linear_shift,spin,if_pos hj]
    ring

end
end Transition.Local
#print axioms Transition.Local.leaf_square
