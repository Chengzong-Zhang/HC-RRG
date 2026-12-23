import P8Hardcore.BernoulliSample
import Mathlib.Data.Nat.Choose.Sum

namespace P8Hardcore

noncomputable section

def binomialMass (n : ℕ) (q : ℝ) (k : ℕ) : ℝ :=
  (n.choose k : ℝ) * q^k * (1 - q)^(n - k)

theorem binomialMass_sum (n : ℕ) (q : ℝ) : (∑ k ∈ Finset.range (n + 1), binomialMass n q k) = 1 := by
  calc
    _ = (q + (1 - q))^n := by
      rw [add_pow]
      apply Finset.sum_congr rfl
      intro k _
      unfold binomialMass
      ring
    _ = _ := by rw [show q + (1 - q) = 1 by ring, one_pow]

private theorem binomialMass_step (n k : ℕ) (hk : k < n) (q : ℝ) :
    binomialMass n q (k + 1) * (((k : ℝ) + 1) * (1 - q)) =
      binomialMass n q k * (((n : ℝ) - k) * q) := by
  have hN : n - k = n - (k + 1) + 1 := by omega
  have hchoose : (n.choose (k + 1) : ℝ) * ((k : ℝ) + 1) =
      (n.choose k : ℝ) * ((n : ℝ) - k) := by
    rw [← Nat.cast_sub hk.le]
    exact_mod_cast Nat.choose_succ_right_eq n k
  unfold binomialMass
  rw [hN, pow_succ q, pow_succ (1 - q)]
  linear_combination (q^k * q * (1 - q)^(n - (k + 1)) * (1 - q)) * hchoose

private theorem binomialMass_adjacent_bound {n K k : ℕ} (hK : 0 < K) (hKn : K < n) (hk : k < n) :
    let q : ℝ := (K : ℝ) / n
    (k < K → binomialMass n q k ≤ binomialMass n q (k + 1)) ∧
      (K ≤ k → binomialMass n q (k + 1) ≤ binomialMass n q k) := by
  let q : ℝ := (K : ℝ) / n
  have hn : 0 < (n : ℝ) := by exact_mod_cast hK.trans hKn
  have hq : 0 < q := div_pos (by exact_mod_cast hK) hn
  have hq₁ : q < 1 := (div_lt_one hn).mpr (by exact_mod_cast hKn)
  have hqN : (n : ℝ) * q = K := by dsimp only [q]; field_simp
  have hη : 0 < ((k : ℝ) + 1) * (1 - q) := mul_pos (by positivity) (sub_pos.mpr hq₁)
  have hnon : 0 ≤ binomialMass n q k := mul_nonneg (mul_nonneg (Nat.cast_nonneg _)
    (pow_nonneg hq.le _)) (pow_nonneg (sub_nonneg.mpr hq₁.le) _)
  have heq : ((n : ℝ) - k) * q - ((k : ℝ) + 1) * (1 - q) = (K : ℝ) - k - 1 + q := by
    linear_combination hqN
  have he := binomialMass_step n k hk q
  constructor
  · intro h
    have h' : (k : ℝ) + 1 ≤ K := by exact_mod_cast h
    have hs : ((k : ℝ) + 1) * (1 - q) ≤ ((n : ℝ) - k) * q := by linarith only [h', hq, heq]
    exact le_of_mul_le_mul_right
      ((mul_le_mul_of_nonneg_left hs hnon).trans_eq he.symm) hη
  · intro h
    have h' : (K : ℝ) ≤ k := by exact_mod_cast h
    have hs : ((n : ℝ) - k) * q ≤ ((k : ℝ) + 1) * (1 - q) := by linarith only [h', hq₁, heq]
    exact le_of_mul_le_mul_right (he.le.trans (mul_le_mul_of_nonneg_left hs hnon)) hη

/-- Choosing the Bernoulli parameter to match the desired sample size
places that size at a mode of the binomial count. -/
theorem binomialMass_le_at_mean {n K k : ℕ} (hK : K ≤ n) (hk : k ≤ n) :
    binomialMass n ((K : ℝ) / n) k ≤ binomialMass n ((K : ℝ) / n) K := by
  by_cases hK₀ : K = 0
  · subst K
    by_cases hk₀ : k = 0
    · subst k; exact le_rfl
    · simp [binomialMass, zero_pow hk₀]
  by_cases hKn : K = n
  · subst K
    have hn : (n : ℝ) ≠ 0 := by exact_mod_cast hK₀
    by_cases he : k = n
    · subst k; exact le_rfl
    · have hne : n - k ≠ 0 := Nat.ne_of_gt (Nat.sub_pos_of_lt (hk.lt_of_ne he))
      simp [binomialMass, hn, zero_pow hne]
  have h0 : 0 < K := Nat.pos_of_ne_zero hK₀
  have h1 : K < n := hK.lt_of_ne hKn
  let q := (K : ℝ) / n
  by_cases h : K ≤ k
  · have hb : ∀ l, K ≤ l → l ≤ n → binomialMass n q l ≤ binomialMass n q K := by
      intro l hl
      induction l, hl using Nat.le_induction with
      | base => intro _; exact le_rfl
      | succ l hl ih =>
        intro hln
        have hlt : l < n := hln
        exact ((binomialMass_adjacent_bound h0 h1 hlt).2 hl).trans (ih hlt.le)
    exact hb k h hk
  · have hb : ∀ l, k ≤ l → l ≤ K → binomialMass n q k ≤ binomialMass n q l := by
      intro l hl
      induction l, hl using Nat.le_induction with
      | base => intro _; exact le_rfl
      | succ l hl ih =>
        intro hlK
        have hlt : l < K := hlK
        exact (ih hlt.le).trans ((binomialMass_adjacent_bound h0 h1 (hlt.trans h1)).1 hlt)
    exact hb K (Nat.le_of_not_ge h) le_rfl

/-- Conditioning independent Bernoulli marks at their mean size costs
at most a factor n+1. This suffices for the exponential support bound. -/
theorem binomialMass_at_mean_ge {n K : ℕ} (hK : K ≤ n) :
    1 / ((n : ℝ) + 1) ≤ binomialMass n ((K : ℝ) / n) K := by
  let q := (K : ℝ) / n
  have h := Finset.sum_le_sum (s := Finset.range (n + 1)) fun k hk =>
    binomialMass_le_at_mean hK (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))
  rw [binomialMass_sum, Finset.sum_const, nsmul_eq_mul, Finset.card_range, Nat.cast_add, Nat.cast_one] at h
  apply (div_le_iff₀ (by positivity)).mpr
  rwa [mul_comm]

open Classical in
def uniformSubsetProb {V : Type*} (S : Finset V) (k : ℕ) (event : Finset V → Prop) : ℝ :=
  ((S.powersetCard k).filter event).card / (S.card.choose k : ℝ)

open Classical in
/-- The uniform fixed-size sample inherits an independent Bernoulli
event bound with only the inverse binomial mass as a penalty. -/
theorem uniformSubsetProb_le_bernoulli {V : Type*} (S : Finset V) {k : ℕ}
    (hk : k ≤ S.card) (event : Finset V → Prop) :
    let q := (k : ℝ) / S.card
    uniformSubsetProb S k event ≤ ((S.card : ℝ) + 1) *
      ∑ Z ∈ S.powerset, if event Z then bernoulliWeight S (fun _ => q) Z else 0 := by
  let q := (k : ℝ) / S.card
  let B := (S.powersetCard k).filter event
  let M := uniformSubsetProb S k event
  let w := q^k * (1 - q)^(S.card - k)
  have hq : 0 ≤ q := by dsimp only [q]; positivity
  have hq₁ : q ≤ 1 := by
    by_cases h : (S.card : ℝ) = 0
    · dsimp only [q]; simp [h]
    · exact (div_le_one (lt_of_le_of_ne (Nat.cast_nonneg _) (Ne.symm h))).mpr (by exact_mod_cast hk)
  have hB : B ⊆ S.powerset := by
    intro Z hZ
    exact Finset.mem_powerset.mpr (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hZ).1).1
  have hmatch (Z : Finset V) (hz : Z ∈ B) : (if event Z then bernoulliWeight S (fun _ => q) Z else 0) = w := by
    obtain ⟨hSZ, hcard⟩ := Finset.mem_powersetCard.mp (Finset.mem_filter.mp hz).1
    rw [if_pos (Finset.mem_filter.mp hz).2, bernoulliWeight, Finset.prod_const, Finset.prod_const,
      Finset.card_sdiff hSZ, hcard]
  have hMass : (B.card : ℝ) * w ≤ ∑ Z ∈ S.powerset, if event Z then bernoulliWeight S (fun _ => q) Z else 0 := by
    calc
      _ = ∑ Z ∈ B, if event Z then bernoulliWeight S (fun _ => q) Z else 0 := by
        rw [← nsmul_eq_mul, ← Finset.sum_const]
        exact Finset.sum_congr rfl fun Z hz => (hmatch Z hz).symm
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hB (fun Z _ _ => by
        split
        · exact bernoulliWeight_nonneg S _ (fun _ => ⟨hq, hq₁⟩) Z
        · exact le_rfl)
  have hb : 0 < (S.card.choose k : ℝ) := by exact_mod_cast Nat.choose_pos hk
  have hM : 0 ≤ M := div_nonneg (Nat.cast_nonneg _) hb.le
  have he : M * binomialMass S.card q k = (B.card : ℝ) * w := by
    change (B.card : ℝ) / (S.card.choose k : ℝ) * binomialMass S.card q k = _
    unfold binomialMass
    field_simp [hb.ne']
    dsimp only [w]
    ring
  have hx := mul_le_mul_of_nonneg_left (binomialMass_at_mean_ge hk) hM
  change M * (1 / ((S.card : ℝ) + 1)) ≤ M * binomialMass S.card q k at hx
  rw [he, mul_one_div] at hx
  have hh := (div_le_iff₀ (show 0 < (S.card : ℝ) + 1 by positivity)).mp (hx.trans hMass)
  simpa only [mul_comm (↑S.card + 1 : ℝ)] using hh

end
end P8Hardcore
