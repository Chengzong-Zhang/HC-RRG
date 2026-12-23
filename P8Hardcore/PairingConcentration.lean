import P8Hardcore.PairingSwitch

namespace P8Hardcore.Pairing

noncomputable section
open Classical

variable {A : Type*} [Fintype A]

def uniformPairingMass (_ : Pairing A) : ℝ := 1 / (Fintype.card (Pairing A) : ℝ)

/-- Two-sided tail under the finite uniform pairing law. -/
def uniformPairingTail (Y : Pairing A → ℝ) (z : ℝ) : ℝ :=
  ∑ p, if z < |Y p| then uniformPairingMass p else 0

private theorem signed_increment_exp_bound (s a d b : ℝ) (hs : s = 1 ∨ s = -1)
    (ha : 0 ≤ a) (hb : 0 < b) (hab : a ≤ 1 / (2 * b)) (hd : d ≤ 2 * b) :
    s * (Real.exp (a * (s * d)) - 1) ≤ 2 * a * max 0 d := by
  rcases hs with rfl | rfl
  · simp only [one_mul]
    by_cases h : 0 ≤ d
    · have h₀ := mul_nonneg ha h
      have h₁ : a * d ≤ 1 := by
        have ht := (le_div_iff₀ (show 0 < 2 * b by positivity)).mp hab
        exact (mul_le_mul_of_nonneg_left hd ha).trans ht
      have he := Real.abs_exp_sub_one_le (show |a * d| ≤ 1 by rwa [abs_of_nonneg h₀])
      rw [max_eq_right h]
      linarith only [(le_abs_self (Real.exp (a * d) - 1)).trans he, abs_of_nonneg h₀]
    · have h₀ : a * d ≤ 0 := mul_nonpos_of_nonneg_of_nonpos ha (le_of_not_ge h)
      have h₁ := Real.exp_le_one_iff.mpr h₀
      rw [max_eq_left (le_of_not_ge h), mul_zero]
      linarith only [h₁]
  · have h := Real.add_one_le_exp (a * (-1 * d))
    have hl := mul_le_mul_of_nonneg_left (le_max_right 0 d) ha
    have hh := mul_nonneg ha (le_max_left 0 d)
    linarith only [h, hl, hh]

private theorem signed_pairing_mgf_derivative (q : A → A → ℝ) (s a : ℝ) :
    let Y (p : Pairing A) := s * (totalWeight q p - partnerMean q)
    HasDerivAt (finiteMGF uniformPairingMass Y)
      (∑ p, uniformPairingMass p * Real.exp (a * Y p) *
        ∑ i, ∑ j, pairCoefficient q i j *
          (s * (Real.exp (a * (s * forceIncrement q p i j)) - 1))) a := by
  intro Y
  let f (p : Pairing A) := Real.exp (a * Y p)
  let k := 1 / (Fintype.card (Pairing A) : ℝ)
  have hd := finiteMGF_derivative uniformPairingMass Y a
  have hdiff (p : Pairing A) (i j : A) (hij : i ≠ j) :
      f (partnerEquiv i j hij p).2.val - f p =
        f p * (Real.exp (a * (s * forceIncrement q p i j)) - 1) := by
    have he : a * Y (partnerEquiv i j hij p).2.val =
        a * Y p + a * (s * forceIncrement q p i j) := by
      simp only [Y, forceIncrement, dif_pos hij]
      ring
    simp only [f, he, Real.exp_add]
    ring
  have he : (∑ p, uniformPairingMass p * (Y p * Real.exp (a * Y p))) =
      ∑ p, uniformPairingMass p * f p * ∑ i, ∑ j, pairCoefficient q i j *
        (s * (Real.exp (a * (s * forceIncrement q p i j)) - 1)) := by
    calc
      _ = (k * s) * ∑ p, (totalWeight q p - partnerMean q) * f p := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun p _ => by dsimp only [k, f, Y, uniformPairingMass]; ring
      _ = _ := by
        rw [centeredTotalWeight_mul_sum q f]
        simp only [Finset.mul_sum]
        conv_rhs => rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro i _
        conv_rhs => rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro j _
        by_cases hij : i ≠ j
        · simp only [dif_pos hij, pairCoefficient, if_pos hij, Finset.mul_sum]
          exact Finset.sum_congr rfl fun p _ => by rw [hdiff p i j hij]; dsimp only [k, f, uniformPairingMass]; ring
        · simp [hij, pairCoefficient]
  rwa [he] at hd

private theorem signed_pairing_mgf_bound [Nonempty (Pairing A)]
    (q : A → A → ℝ) (hq : ∀ x y, q x y = q y x) (b : ℝ) (hb : 0 < b)
    (hq₀ : ∀ x y, 0 ≤ q x y ∧ q x y ≤ b) (hN : 1 < (Fintype.card A : ℝ))
    (s : ℝ) (hs : s = 1 ∨ s = -1) (θ : ℝ) (hθ : θ ∈ Set.Icc 0 (1 / (2 * b))) :
    finiteMGF uniformPairingMass (fun p => s * (totalWeight q p - partnerMean q)) θ ≤
      Real.exp ((2 * pairVarianceProxy q) * θ^2) := by
  let Y (p : Pairing A) := s * (totalWeight q p - partnerMean q)
  let F := finiteMGF uniformPairingMass Y
  let v := pairVarianceProxy q
  have hμ (p : Pairing A) : 0 ≤ uniformPairingMass p := by unfold uniformPairingMass; positivity
  have h0 : F 0 = 1 := by
    unfold F finiteMGF uniformPairingMass
    simp only [zero_mul, Real.exp_zero, mul_one, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    rw [mul_one_div, div_self (by exact_mod_cast Fintype.card_ne_zero)]
  refine mgf_le_exp_of_derivative F _ (2 * v) θ hθ.1 h0
    (fun a => signed_pairing_mgf_derivative q s a) ?_
  intro a ha
  have hab : a ≤ 1 / (2 * b) := ha.2.trans hθ.2
  have hdiff (p : Pairing A) (i j : A) : forceIncrement q p i j ≤ 2 * b := by
    by_cases hij : i ≠ j
    · rw [forceIncrement, dif_pos hij, totalWeight_forcePair_sub q hq]
      linarith only [(hq₀ i j).2, (hq₀ (p.val i) (p.val j)).2,
        (hq₀ i (p.val i)).1, (hq₀ j (p.val j)).1]
    · rw [forceIncrement, dif_neg hij]
      positivity
  have hc (i j : A) : 0 ≤ pairCoefficient q i j := by
    unfold pairCoefficient
    split
    · exact div_nonneg (hq₀ i j).1 (mul_nonneg (by norm_num) (sub_nonneg.mpr hN.le))
    · exact le_rfl
  have he (p : Pairing A) :
      (∑ i, ∑ j, pairCoefficient q i j *
        (s * (Real.exp (a * (s * forceIncrement q p i j)) - 1))) ≤ 2 * a * (2 * v) := by
    calc
      _ ≤ ∑ i, ∑ j, pairCoefficient q i j * (2 * a * max 0 (forceIncrement q p i j)) :=
        Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left
          (signed_increment_exp_bound s a _ b hs ha.1 hb hab (hdiff p i j)) (hc i j)
      _ = (2 * a) * ∑ i, ∑ j, pairCoefficient q i j * max 0 (forceIncrement q p i j) := by
        simp only [Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (forcePair_increment_budget q hq (fun i j => (hq₀ i j).1) hN p)
        (mul_nonneg (by norm_num) ha.1)
  unfold F finiteMGF
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro p _
  exact (mul_le_mul_of_nonneg_left (he p) (mul_nonneg (hμ p) (Real.exp_nonneg _))).trans_eq (by ring)

/-- Two-sided Bernstein concentration for bounded nonnegative weights of
the unordered pairs in a uniform perfect pairing. -/
theorem uniform_pairing_bernstein [Nonempty (Pairing A)]
    (q : A → A → ℝ) (hq : ∀ x y, q x y = q y x) (b : ℝ) (hb : 0 < b)
    (hq₀ : ∀ x y, 0 ≤ q x y ∧ q x y ≤ b) (hN : 1 < (Fintype.card A : ℝ))
    (z : ℝ) (hz : 0 < z) :
    (∑ p, if z < |totalWeight q p - partnerMean q| then uniformPairingMass p else 0) ≤
      2 * Real.exp (-(z^2 / (8 * (pairVarianceProxy q + b * z)))) := by
  let Y (p : Pairing A) := totalWeight q p - partnerMean q
  let v := pairVarianceProxy q
  have hv : 0 ≤ v := div_nonneg
    (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
    (mul_nonneg (by norm_num) (sub_nonneg.mpr hN.le))
  have hμ (p : Pairing A) : 0 ≤ uniformPairingMass p := by unfold uniformPairingMass; positivity
  have he (s : ℝ) (hs : s = 1 ∨ s = -1) :
      (∑ p, if z < s * Y p then uniformPairingMass p else 0) ≤
        Real.exp (-(z^2 / (8 * (v + b * z)))) := by
    refine (finite_bernstein_from_mgf uniformPairingMass (fun p => s * Y p) hμ (2 * b) (2 * v) z
      (by positivity) (by positivity) hz
      (fun a ha => signed_pairing_mgf_bound q hq b hb hq₀ hN s hs a ha)).trans_eq ?_
    rw [show 4 * (2 * v + 2 * b * z) = 8 * (v + b * z) by ring]
  calc
    _ ≤ (∑ p, if z < 1 * Y p then uniformPairingMass p else 0) +
        ∑ p, if z < (-1) * Y p then uniformPairingMass p else 0 := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_le_sum
      intro p _
      change (if z < |Y p| then uniformPairingMass p else 0) ≤ _
      by_cases hp : 0 ≤ Y p
      · have hn : ¬z < (-1) * Y p := by linarith
        simp only [abs_of_nonneg hp, one_mul, if_neg hn, add_zero, le_rfl]
      · have hn : ¬z < 1 * Y p := by linarith [le_of_not_ge hp]
        simp only [abs_of_nonpos (le_of_not_ge hp), neg_one_mul, if_neg hn, zero_add, le_rfl]
    _ ≤ _ := (add_le_add (he 1 (Or.inl rfl)) (he (-1) (Or.inr rfl))).trans_eq (by ring)

/-- Signed edge weights are handled by their positive and negative parts,
with the same variance proxy and an absolute change in constants. -/
theorem uniform_pairing_bernstein_signed [Nonempty (Pairing A)]
    (q : A → A → ℝ) (hq : ∀ x y, q x y = q y x) (b : ℝ) (hb : 0 < b)
    (hq₀ : ∀ x y, |q x y| ≤ b) (hN : 1 < (Fintype.card A : ℝ))
    (z : ℝ) (hz : 0 < z) :
    (∑ p, if z < |totalWeight q p - partnerMean q| then uniformPairingMass p else 0) ≤
      4 * Real.exp (-(z^2 / (32 * (pairVarianceProxy q + b * z)))) := by
  let q₁ (a b : A) := max 0 (q a b)
  let q₂ (a b : A) := max 0 (-q a b)
  let D := 2 * ((Fintype.card A : ℝ) - 1)
  have hD : 0 < D := mul_pos (by norm_num) (sub_pos.mpr hN)
  have h₁ (a c : A) : 0 ≤ q₁ a c ∧ q₁ a c ≤ |q a c| :=
    ⟨le_max_left _ _, max_le (abs_nonneg _) (le_abs_self _)⟩
  have h₂ (a c : A) : 0 ≤ q₂ a c ∧ q₂ a c ≤ |q a c| :=
    ⟨le_max_left _ _, max_le (abs_nonneg _) (neg_le_abs _)⟩
  let Y (p : Pairing A) := totalWeight q p - partnerMean q
  let Y₁ (p : Pairing A) := totalWeight q₁ p - partnerMean q₁
  let Y₂ (p : Pairing A) := totalWeight q₂ p - partnerMean q₂
  have he (a b : A) : q a b = q₁ a b - q₂ a b := by
    by_cases h : 0 ≤ q a b
    · simp [q₁, q₂, max_eq_right h, max_eq_left (neg_nonpos.mpr h)]
    · have h' := le_of_not_ge h
      simp [q₁, q₂, max_eq_right (neg_nonneg.mpr h'), max_eq_left h']
  have ht (p : Pairing A) : Y p = Y₁ p - Y₂ p := by
    have hW : totalWeight q p = totalWeight q₁ p - totalWeight q₂ p := by
      unfold totalWeight
      rw [← sub_div, ← Finset.sum_sub_distrib]
      exact congrArg (· / 2) (Finset.sum_congr rfl fun a _ => he a (p.val a))
    have hm : partnerMean q = partnerMean q₁ - partnerMean q₂ := by
      simp only [partnerMean, ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro a _
      apply Finset.sum_congr rfl
      intro b _
      by_cases h : a ≠ b
      · rw [if_pos h, if_pos h, if_pos h, ← sub_div, ← he a b]
      · simp [h]
    dsimp only [Y, Y₁, Y₂]
    rw [hW, hm]
    ring
  have hv (r : A → A → ℝ) : 0 ≤ pairVarianceProxy r :=
    div_nonneg (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) hD.le
  have htail (r : A → A → ℝ) (hs : ∀ a c, r a c = r c a)
      (h : ∀ a c, 0 ≤ r a c ∧ r a c ≤ |q a c|) :
      (∑ p, if z / 2 < |totalWeight r p - partnerMean r| then uniformPairingMass p else 0) ≤
        2 * Real.exp (-(z^2 / (32 * (pairVarianceProxy q + b * z)))) := by
    refine (uniform_pairing_bernstein r hs b hb
      (fun a c => ⟨(h a c).1, (h a c).2.trans (hq₀ a c)⟩) hN (z / 2) (by positivity)).trans ?_
    have hV : pairVarianceProxy r ≤ pairVarianceProxy q := by
      apply div_le_div_of_nonneg_right _ hD.le
      exact Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun c _ =>
        (pow_le_pow_left₀ (h a c).1 (h a c).2 2).trans_eq (sq_abs _)
    apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr _) (by norm_num)
    apply neg_le_neg
    rw [div_pow, div_div]
    have hp : 0 < pairVarianceProxy r + b * (z / 2) :=
      add_pos_of_nonneg_of_pos (hv r) (mul_pos hb (half_pos hz))
    apply div_le_div_of_nonneg_left (sq_nonneg _) (by positivity)
    linarith only [hV, mul_nonneg hb.le hz.le]
  have hq₁ (a c : A) : q₁ a c = q₁ c a := congrArg (max 0) (hq a c)
  have hq₂ (a c : A) : q₂ a c = q₂ c a := congrArg (fun x => max 0 (-x)) (hq a c)
  calc
    _ ≤ (∑ p, if z / 2 < |Y₁ p| then uniformPairingMass p else 0) +
        ∑ p, if z / 2 < |Y₂ p| then uniformPairingMass p else 0 := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_le_sum
      intro p _
      have hμ : 0 ≤ uniformPairingMass p := by unfold uniformPairingMass; positivity
      change (if z < |Y p| then uniformPairingMass p else 0) ≤ _
      by_cases h : z < |Y p|
      · rw [if_pos h]
        by_cases h' : z / 2 < |Y₁ p|
        · rw [if_pos h']
          exact le_add_of_nonneg_right (by split <;> positivity)
        · have h'' : z / 2 < |Y₂ p| := by
            have ht' := abs_sub (Y₁ p) (Y₂ p)
            rw [ht p] at h
            linarith only [ht', h, le_of_not_gt h']
          simp only [if_neg h', if_pos h'', zero_add, le_rfl]
      · rw [if_neg h]
        exact add_nonneg (by split <;> positivity) (by split <;> positivity)
    _ ≤ _ := (add_le_add (htail q₁ hq₁ h₁) (htail q₂ hq₂ h₂)).trans_eq (by ring)

theorem pairing_bernstein_of_statistic [Nonempty (Pairing A)]
    (q : A → A → ℝ) (Y : Pairing A → ℝ) (m : ℝ)
    (hY : ∀ p, totalWeight q p = Y p) (hm : partnerMean q = m)
    (hq : ∀ a b, q a b = q b a) (B : ℝ) (hB : 0 < B)
    (hqB : ∀ a b, |q a b| ≤ 2 * B) (hN : 1 < (Fintype.card A : ℝ))
    (V : ℝ) (hVq : pairVarianceProxy q ≤ 4 * V) (z : ℝ) (hz : 0 < z) :
    uniformPairingTail (fun p => Y p - m) z ≤
      4 * Real.exp (-(z^2 / (128 * (V + B * z)))) := by
  unfold uniformPairingTail
  have he : (∑ p, if z < |Y p - m| then uniformPairingMass p else 0) =
      ∑ p, if z < |totalWeight q p - partnerMean q| then uniformPairingMass p else 0 :=
    Finset.sum_congr rfl fun p _ => congrArg (fun x : ℝ => if z < |x| then uniformPairingMass p else 0)
      (congrArg₂ (· - ·) (hY p).symm hm.symm)
  rw [he]
  refine (uniform_pairing_bernstein_signed q hq (2 * B) (by positivity) hqB hN z hz).trans ?_
  apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (neg_le_neg ?_)) (by norm_num)
  have hqV : 0 ≤ pairVarianceProxy q :=
    div_nonneg (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
      (mul_nonneg (by norm_num) (sub_nonneg.mpr hN.le))
  apply div_le_div_of_nonneg_left (sq_nonneg _) (by positivity)
  linarith only [hVq, mul_nonneg hB.le hz.le]

end
end P8Hardcore.Pairing
