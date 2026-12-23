import P8Hardcore.PairingMatrix

namespace P8Hardcore.Pairing

noncomputable section
open Classical

variable {A : Type*} [Fintype A]

def uniformPairingProb (event : Pairing A → Prop) : ℝ :=
  ∑ p, if event p then uniformPairingMass p else 0

theorem uniformPairingProb_eq_card (event : Pairing A → Prop) :
    uniformPairingProb event = (Nat.card {p : Pairing A // event p} : ℝ) / Nat.card (Pairing A) := by
  simp only [uniformPairingProb, uniformPairingMass, ← Finset.sum_filter, Finset.sum_const,
    nsmul_eq_mul, Nat.card_eq_fintype_card, Fintype.card_subtype, mul_one_div]

theorem uniformPairingProb_two_pairs [Nonempty (Pairing A)]
    (a b : A) (hab : a ≠ b) (c e : WithoutPair a b) (hce : c ≠ e) :
    uniformPairingProb (fun p : Pairing A => p.val a = b ∧ p.val c.val = e.val) =
      (((Fintype.card A : ℝ) - 1) * ((Fintype.card A : ℝ) - 3))⁻¹ := by
  let E : {p : Pairing A // p.val a = b ∧ p.val c.val = e.val} ≃
      {p : PairingWith a b // p.val.val c.val = e.val} :=
    { toFun := fun p => ⟨⟨p.val, p.property.1⟩, p.property.2⟩
      invFun := fun p => ⟨p.val.val, p.val.property, p.property⟩
      left_inv := fun p => Subtype.ext rfl
      right_inv := fun p => Subtype.ext rfl }
  rw [uniformPairingProb_eq_card, Nat.card_congr E]
  simpa only [Nat.card_eq_fintype_card] using uniform_two_pairs_probability a b hab c e hce

theorem uniformPairingProb_union_le {I : Type*} (S : Finset I) (events : I → Pairing A → Prop) :
    uniformPairingProb (fun p => ∃ j ∈ S, events j p) ≤ ∑ j ∈ S, uniformPairingProb (events j) := by
  unfold uniformPairingProb
  rw [Finset.sum_comm]
  apply Finset.sum_le_sum
  intro p _
  have hp : 0 ≤ uniformPairingMass p := by unfold uniformPairingMass; positivity
  by_cases h : ∃ j ∈ S, events j p
  · obtain ⟨j, hj, he⟩ := h
    rw [if_pos ⟨j, hj, he⟩]
    have hg := Finset.single_le_sum
      (f := fun j => if events j p then uniformPairingMass p else 0)
      (fun j _ => by by_cases h' : events j p <;> simp [h', hp]) hj
    exact (by simpa only [if_pos he] using hg)
  · rw [if_neg h]
    exact Finset.sum_nonneg fun j _ => by by_cases h' : events j p <;> simp [h', hp]

/-- Union bound for any finite family of prescriptions of k disjoint
pairs. Suitably counting the family is the remaining combinatorial task. -/
theorem uniformPairingProb_prescription_union {I : Type*} (S : Finset I)
    (B : I → A → Prop) (q : ∀ j, Pairing {x // B j x}) {m k : ℕ}
    (hA : Fintype.card A = 2 * m) (hB : ∀ j, Fintype.card {x // B j x} = 2 * k)
    (hk : 2 * k ≤ m) :
    uniformPairingProb (fun p => ∃ j ∈ S, ∀ x : {x // B j x}, p.val x.val = ((q j).val x).val) ≤
      (S.card : ℝ) * (1 / (m : ℝ))^k := by
  refine (uniformPairingProb_union_le S _).trans ?_
  rw [← nsmul_eq_mul, ← Finset.sum_const]
  exact Finset.sum_le_sum fun j _ => by
    rw [uniformPairingProb_eq_card]
    exact uniform_prescribed_probability_le (B j) (q j) hA (hB j) hk

variable {n d : ℕ}

abbrev ParallelWitness (n d : ℕ) :=
  (Fin n × Fin n) × ((Fin d × Fin d) × (Fin d × Fin d))

def IsParallelWitness (p : Pairing (HalfEdge n d)) (w : ParallelWitness n d) : Prop :=
  let ((i, j), ((a, b), (c, e))) := w
  i ≠ j ∧ a ≠ b ∧ c ≠ e ∧ p.val (i, a) = (j, c) ∧ p.val (i, b) = (j, e)

def parallelWitnessCount (p : Pairing (HalfEdge n d)) : ℝ :=
  ∑ w : ParallelWitness n d, if IsParallelWitness p w then 1 else 0

theorem parallelWitness_probability_le [Nonempty (Pairing (HalfEdge n d))]
    (w : ParallelWitness n d) (hN : 3 ≤ (n : ℝ) * d) :
    uniformPairingProb (fun p => IsParallelWitness p w) ≤
      (((n : ℝ) * d - 1) * ((n : ℝ) * d - 3))⁻¹ := by
  obtain ⟨⟨i, j⟩, ⟨a, b⟩, ⟨c, e⟩⟩ := w
  have hf : 0 ≤ (((n : ℝ) * d - 1) * ((n : ℝ) * d - 3))⁻¹ :=
    inv_nonneg.mpr (mul_nonneg (by linarith) (by linarith))
  by_cases h : i ≠ j ∧ a ≠ b ∧ c ≠ e
  · let x : HalfEdge n d := (i, a)
    let y : HalfEdge n d := (j, c)
    have hxy : x ≠ y := fun he => h.1 (congrArg Prod.fst he)
    let u : WithoutPair x y :=
      ⟨(i, b), fun he => h.2.1 (congrArg Prod.snd he).symm, fun he => h.1 (congrArg Prod.fst he)⟩
    let v : WithoutPair x y :=
      ⟨(j, e), fun he => h.1 (congrArg Prod.fst he).symm, fun he => h.2.2 (congrArg Prod.snd he).symm⟩
    have huv : u ≠ v := fun he => h.1 (congrArg (fun z : WithoutPair x y => z.val.1) he)
    have hE : (fun p => IsParallelWitness p ((i, j), (a, b), (c, e))) =
        (fun p : Pairing (HalfEdge n d) => p.val x = y ∧ p.val u.val = v.val) := by
      funext p
      exact propext ⟨fun hp => hp.2.2.2, fun hp => ⟨h.1, h.2.1, h.2.2, hp⟩⟩
    have heq : (Fintype.card (HalfEdge n d) : ℝ) = (n : ℝ) * d := by simp [HalfEdge]
    exact (congrArg uniformPairingProb hE).le.trans
      ((uniformPairingProb_two_pairs x y hxy u v huv).le.trans
        (congrArg (fun x : ℝ => ((x - 1) * (x - 3))⁻¹) heq).le)
  · have hE : ∀ p : Pairing (HalfEdge n d), ¬IsParallelWitness p ((i, j), (a, b), (c, e)) :=
      fun _ hp => h ⟨hp.1, hp.2.1, hp.2.2.1⟩
    have hzero : uniformPairingProb (fun p => IsParallelWitness p ((i, j), (a, b), (c, e))) = 0 :=
      Finset.sum_eq_zero fun p _ => if_neg (hE p)
    exact hzero.le.trans hf

def uniformPairingExpectation (f : Pairing A → ℝ) : ℝ :=
  ∑ p, uniformPairingMass p * f p

private theorem uniformPairingExpectation_count {I : Type*} [Fintype I] (E : Pairing A → I → Prop) :
    uniformPairingExpectation (fun p => ∑ i, if E p i then 1 else 0) =
      ∑ i, uniformPairingProb (fun p => E p i) := by
  simp only [uniformPairingExpectation, uniformPairingProb, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun p _ => by split <;> simp

/-- The expected number of ordered parallel-edge witnesses is bounded
by a constant depending only on d. -/
theorem expected_parallelWitnessCount_le [Nonempty (Pairing (HalfEdge n d))]
    (hN : 6 ≤ (n : ℝ) * d) :
    uniformPairingExpectation (parallelWitnessCount (n := n) (d := d)) ≤ 4 * (d : ℝ)^2 := by
  let N := (n : ℝ) * d
  have hN' : 6 ≤ N := hN
  calc
    _ = ∑ w : ParallelWitness n d, uniformPairingProb (fun p => IsParallelWitness p w) :=
      uniformPairingExpectation_count IsParallelWitness
    _ ≤ ∑ _ : ParallelWitness n d, (((N - 1) * (N - 3))⁻¹) :=
      Finset.sum_le_sum fun w _ => parallelWitness_probability_le w (by linarith)
    _ ≤ _ := by
      simp only [ParallelWitness, Finset.sum_const, Finset.card_univ, Fintype.card_prod,
        Fintype.card_fin, nsmul_eq_mul, Nat.cast_mul, ← div_eq_mul_inv]
      apply (div_le_iff₀ (show 0 < (N - 1) * (N - 3) from mul_pos (by linarith) (by linarith))).mpr
      have hp : N * N / 4 ≤ (N - 1) * (N - 3) := by
        have h := mul_le_mul (show N / 2 ≤ N - 1 by linarith) (show N / 2 ≤ N - 3 by linarith)
          (show 0 ≤ N / 2 by linarith) (show 0 ≤ N - 1 by linarith)
        linarith only [h]
      have h := mul_le_mul_of_nonneg_left hp (show 0 ≤ 4 * (d : ℝ)^2 by positivity)
      dsimp only [N] at h ⊢
      linarith only [h]

def loopWitnessCount (p : Pairing (HalfEdge n d)) : ℝ :=
  totalWeight (fun a b => if a.1 = b.1 then 1 else 0) p

private theorem uniformPairingExpectation_totalWeight [Nonempty (Pairing A)] (q : A → A → ℝ) :
    uniformPairingExpectation (totalWeight q) = partnerMean q := by
  unfold uniformPairingExpectation uniformPairingMass
  rw [← Finset.mul_sum, totalWeight_sum_eq_partnerMean q, ← mul_assoc,
    div_mul_cancel₀ _ (by exact_mod_cast Fintype.card_ne_zero), one_mul]

theorem expected_loopWitnessCount_le [Nonempty (Pairing (HalfEdge n d))]
    (hN : 2 ≤ (n : ℝ) * d) :
    uniformPairingExpectation (loopWitnessCount (n := n) (d := d)) ≤ (d : ℝ) / 2 := by
  let q (a b : HalfEdge n d) : ℝ := if a.1 = b.1 then 1 else 0
  let Q (i j : Fin n) : ℝ := if i = j then 1 / 2 else 0
  have hq : q = liftMatrixWeight Q := by
    funext a b
    by_cases h : a.1 = b.1 <;> simp [q, Q, liftMatrixWeight, h]
  refine (uniformPairingExpectation_totalWeight q).le.trans ?_
  rw [hq, partnerMean_liftMatrix]
  unfold matrixCenter Q
  have hh (i : Fin n) : (∑ j : Fin n, if i = j then (1 / 2 : ℝ) else 0) = 1 / 2 := by simp
  simp only [hh, if_pos rfl, if_true, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  apply (div_le_iff₀ (show 0 < (n : ℝ) * d - 1 by linarith)).mpr
  have hn : (1 : ℝ) ≤ n := by
    have hp : 0 < n := Nat.pos_of_ne_zero (fun h => by norm_num [h] at hN)
    exact_mod_cast hp
  linarith only [mul_nonneg (sub_nonneg.mpr hn) (Nat.cast_nonneg (α := ℝ) d)]

/-- The two measurable defect counts detect exactly the obstruction
to realizing a simple regular graph. -/
theorem simple_iff_defectCounts_zero (p : Pairing (HalfEdge n d)) :
    (∃ G : RegularGraph d n, Realizes G.val p) ↔
      loopWitnessCount p = 0 ∧ parallelWitnessCount p = 0 := by
  rw [exists_realization_iff_simple]
  have hl : loopWitnessCount p = 0 ↔ ∀ (v : Fin n) (i : Fin d), (p.val (v, i)).1 ≠ v := by
    unfold loopWitnessCount totalWeight
    constructor
    · intro h i a hloop
      have hh : 1 ≤ ∑ x : HalfEdge n d, if x.1 = (p.val x).1 then (1 : ℝ) else 0 := by
        have hs := Finset.single_le_sum
          (f := fun x : HalfEdge n d => if x.1 = (p.val x).1 then (1 : ℝ) else 0)
          (fun x _ => by dsimp only; split <;> norm_num) (Finset.mem_univ (i, a))
        simpa only [Prod.fst, if_pos hloop.symm] using hs
      linarith only [h, hh]
    · intro h
      rw [show (∑ x : HalfEdge n d, if x.1 = (p.val x).1 then (1 : ℝ) else 0) = 0 from
        Finset.sum_eq_zero (fun x _ => if_neg (fun he => h x.1 x.2 he.symm)), zero_div]
  constructor
  · rintro ⟨hloop, hinj⟩
    refine ⟨hl.mpr hloop, ?_⟩
    apply Finset.sum_eq_zero
    intro w _
    apply if_neg
    obtain ⟨⟨i, j⟩, ⟨a, b⟩, ⟨c, e⟩⟩ := w
    intro h
    exact h.2.1 (hinj i ((congrArg Prod.fst h.2.2.2.1).trans (congrArg Prod.fst h.2.2.2.2).symm))
  · rintro ⟨h0, hP⟩
    refine ⟨hl.mp h0, fun i a b he => ?_⟩
    by_cases hab : a = b
    · exact hab
    exfalso
    let j := (p.val (i, a)).1
    let c := (p.val (i, a)).2
    let e := (p.val (i, b)).2
    have hij : i ≠ j := (hl.mp h0 i a).symm
    have hce : c ≠ e := fun h => hab (congrArg Prod.snd (p.val.injective (Prod.ext he h)))
    let w : ParallelWitness n d := ((i, j), (a, b), (c, e))
    have hw : IsParallelWitness p w := ⟨hij, hab, hce, Prod.ext rfl rfl, Prod.ext he.symm rfl⟩
    have hp := Finset.single_le_sum
      (f := fun w => if IsParallelWitness p w then (1 : ℝ) else 0)
      (fun w _ => by dsimp only; split <;> norm_num) (Finset.mem_univ w)
    change (if IsParallelWitness p w then (1 : ℝ) else 0) ≤ parallelWitnessCount p at hp
    rw [if_pos hw, hP] at hp
    norm_num at hp

private theorem uniformPairingProb_complement [Nonempty (Pairing A)] (E : Pairing A → Prop) :
    uniformPairingProb E + uniformPairingProb (fun p => ¬E p) = 1 := by
  unfold uniformPairingProb
  rw [← Finset.sum_add_distrib]
  calc
    _ = ∑ p : Pairing A, uniformPairingMass p :=
      Finset.sum_congr rfl fun p _ => by by_cases h : E p <;> simp [h]
    _ = _ := by
      simp only [uniformPairingMass, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one_div]
      exact div_self (by exact_mod_cast Fintype.card_ne_zero)

private theorem markov_pairing (F : Pairing A → ℝ) (hF : ∀ p, 0 ≤ F p) (z : ℝ) :
    z * uniformPairingProb (fun p => z < F p) ≤ uniformPairingExpectation F := by
  unfold uniformPairingProb uniformPairingExpectation
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro p _
  have hμ : 0 ≤ uniformPairingMass p := by unfold uniformPairingMass; positivity
  split_ifs with h
  · rw [mul_comm z]
    exact mul_le_mul_of_nonneg_left h.le hμ
  · rw [mul_zero]
    exact mul_nonneg hμ (hF p)

private theorem uniformPairingExpectation_add (F H : Pairing A → ℝ) :
    uniformPairingExpectation (fun p => F p + H p) =
      uniformPairingExpectation F + uniformPairingExpectation H := by
  simp only [uniformPairingExpectation, mul_add, Finset.sum_add_distrib]

private theorem pairing_median_le_of_expectation [Nonempty (Pairing A)] (F : Pairing A → ℝ)
    (B : ℝ) (hB : 0 < B) (hF : ∀ p, 0 ≤ F p) (he : uniformPairingExpectation F ≤ B / 2) :
    1 / 2 ≤ uniformPairingProb (fun p => F p ≤ B) := by
  have hp : uniformPairingProb (fun p => B < F p) ≤ 1 / 2 := by
    have h := (markov_pairing F hF B).trans he
    exact (mul_le_mul_left hB).mp (h.trans_eq (by ring))
  have htot := uniformPairingProb_complement (fun p => B < F p)
  have heq : (fun p => ¬B < F p) = (fun p => F p ≤ B) :=
    funext fun p => propext not_lt
  rw [heq] at htot
  linarith only [hp, htot]

/-- At least half of all pairings have a uniformly bounded number of
defect witnesses. This supplies the initial class for repair switchings. -/
theorem uniformPairingProb_bounded_defects [Nonempty (Pairing (HalfEdge n d))]
    (hN : 6 ≤ (n : ℝ) * d) :
    1 / 2 ≤ uniformPairingProb (fun p : Pairing (HalfEdge n d) =>
      loopWitnessCount p + parallelWitnessCount p ≤ (d : ℝ) + 8 * (d : ℝ)^2) := by
  let F (p : Pairing (HalfEdge n d)) := loopWitnessCount p + parallelWitnessCount p
  let B := (d : ℝ) + 8 * (d : ℝ)^2
  have hd : 0 < (d : ℝ) := by
    have h : d ≠ 0 := fun e => by norm_num [e] at hN
    exact_mod_cast Nat.pos_of_ne_zero h
  have hB : 0 < B := add_pos_of_pos_of_nonneg hd (mul_nonneg (by norm_num) (sq_nonneg _))
  have hF (p : Pairing (HalfEdge n d)) : 0 ≤ F p := by
    unfold F loopWitnessCount totalWeight parallelWitnessCount
    exact add_nonneg (div_nonneg (Finset.sum_nonneg fun a _ => by dsimp only; split <;> norm_num)
      (by norm_num))
      (Finset.sum_nonneg fun w _ => by split <;> norm_num)
  have he : uniformPairingExpectation F ≤ B / 2 := by
    have h := add_le_add (expected_loopWitnessCount_le (show 2 ≤ (n : ℝ) * d by linarith))
      (expected_parallelWitnessCount_le hN)
    exact (uniformPairingExpectation_add loopWitnessCount parallelWitnessCount).le.trans
      (h.trans_eq (by dsimp only [B]; ring))
  exact pairing_median_le_of_expectation F B hB hF he

end
end P8Hardcore.Pairing
