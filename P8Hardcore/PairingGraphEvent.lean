import P8Hardcore.PairingMatrix
import P8Hardcore.GraphEvent

namespace P8Hardcore

noncomputable section
open Classical

theorem Pairing.adjacencyMultiplicity_of_realizes {n d : ℕ} {G : Graph n}
    {p : Pairing (HalfEdge n d)} (hp : Realizes G p) (i j : Fin n) :
    Pairing.adjacencyMultiplicity p i j = adjacencyEntry G i j := by
  unfold Pairing.adjacencyMultiplicity adjacencyEntry
  by_cases h : G.Adj i j
  · obtain ⟨a, ha⟩ := (hp.2 i j).mp h
    rw [if_pos h, Finset.sum_eq_single a, if_pos ha]
    · intro b _ hb
      exact if_neg fun he => hb (hp.1 i (he.trans ha.symm))
    · simp
  · rw [if_neg h]
    exact Finset.sum_eq_zero fun a _ => if_neg fun ha => h ((hp.2 i j).mpr ⟨a, ha⟩)

theorem Pairing.adjacencyMultiplicity_symm {n d : ℕ} (p : Pairing (HalfEdge n d)) (i j : Fin n) :
    Pairing.adjacencyMultiplicity p i j = Pairing.adjacencyMultiplicity p j i := by
  let S (i j : Fin n) := {a : Fin d // (p.val (i, a)).1 = j}
  let e : S i j ≃ S j i :=
    { toFun := fun a => ⟨(p.val (i, a.val)).2, by
        have he : (j, (p.val (i, a.val)).2) = p.val (i, a.val) :=
          Prod.ext a.property.symm rfl
        rw [he, p.property.1 _]⟩
      invFun := fun a => ⟨(p.val (j, a.val)).2, by
        have he : (i, (p.val (j, a.val)).2) = p.val (j, a.val) :=
          Prod.ext a.property.symm rfl
        rw [he, p.property.1 _]⟩
      left_inv := fun a => Subtype.ext (by
        have he : (j, (p.val (i, a.val)).2) = p.val (i, a.val) :=
          Prod.ext a.property.symm rfl
        change (p.val (j, (p.val (i, a.val)).2)).2 = a.val
        rw [he, p.property.1 _])
      right_inv := fun a => Subtype.ext (by
        have he : (i, (p.val (j, a.val)).2) = p.val (j, a.val) :=
          Prod.ext a.property.symm rfl
        change (p.val (i, (p.val (j, a.val)).2)).2 = a.val
        rw [he, p.property.1 _]) }
  unfold Pairing.adjacencyMultiplicity
  simp only [Finset.sum_boole, ← Fintype.card_subtype]
  exact_mod_cast Fintype.card_congr e

namespace Pairing

variable {n d : ℕ}

def cutMatrix (S T : Finset (Fin n)) (i j : Fin n) : ℝ :=
  ((if i ∈ S ∧ j ∈ T then 1 else 0) + (if i ∈ T ∧ j ∈ S then 1 else 0)) / 2

def pairingCut (p : Pairing (HalfEdge n d)) (S T : Finset (Fin n)) : ℝ :=
  ∑ i ∈ S, ∑ j ∈ T, adjacencyMultiplicity p i j

theorem pairingCut_of_realizes {G : Graph n} {p : Pairing (HalfEdge n d)}
    (hp : Realizes G p) (S T : Finset (Fin n)) : pairingCut p S T = cutCount G S T :=
  Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => adjacencyMultiplicity_of_realizes hp i j

private theorem cutMatrix_range (S T : Finset (Fin n)) (i j : Fin n) :
    0 ≤ cutMatrix S T i j ∧ cutMatrix S T i j ≤ 1 := by
  unfold cutMatrix
  split_ifs <;> norm_num

private theorem cutMatrix_symm (S T : Finset (Fin n)) (i j : Fin n) :
    cutMatrix S T i j = cutMatrix S T j i := by
  unfold cutMatrix
  simp only [show (j ∈ S ∧ i ∈ T) ↔ (i ∈ T ∧ j ∈ S) from and_comm,
    show (j ∈ T ∧ i ∈ S) ↔ (i ∈ S ∧ j ∈ T) from and_comm]
  ring

private theorem matrixStatistic_cutMatrix (p : Pairing (HalfEdge n d)) (S T : Finset (Fin n)) :
    matrixStatistic p (cutMatrix S T) = pairingCut p S T := by
  have hs (S T : Finset (Fin n)) :
      (∑ i, ∑ j, adjacencyMultiplicity p i j * (if i ∈ S ∧ j ∈ T then 1 else 0)) =
        pairingCut p S T := by
    unfold pairingCut
    conv_rhs => rw [← Finset.filter_univ_mem S, ← Finset.filter_univ_mem T]
    simp only [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro i _
    by_cases hi : i ∈ S
    · simp only [hi, true_and, if_true, mul_ite, mul_one, mul_zero]
    · simp [hi]
  have hsym : pairingCut p S T = pairingCut p T S := by
    unfold pairingCut
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => adjacencyMultiplicity_symm p j i
  simp only [matrixStatistic, cutMatrix, ← mul_div_assoc, mul_add, ← Finset.sum_div, Finset.sum_add_distrib,
    hs, ← hsym]
  ring

private theorem cutMatrix_sum (S T : Finset (Fin n)) :
    (∑ i, ∑ j, cutMatrix S T i j) = (S.card : ℝ) * T.card := by
  have hs (S T : Finset (Fin n)) :
      (∑ i : Fin n, ∑ j : Fin n, if i ∈ S ∧ j ∈ T then (1 : ℝ) else 0) = (S.card : ℝ) * T.card := by
    calc
      _ = ∑ i, if i ∈ S then (T.card : ℝ) else 0 := by
        apply Finset.sum_congr rfl
        intro i _
        by_cases hi : i ∈ S
        · simp [hi]
        · simp [hi]
      _ = _ := by
        rw [← Finset.sum_filter, Finset.filter_univ_mem, Finset.sum_const, nsmul_eq_mul]
  simp only [cutMatrix, ← Finset.sum_div, Finset.sum_add_distrib, hs]
  ring

private theorem cutMatrix_diag (S T : Finset (Fin n)) :
    (∑ i, cutMatrix S T i i) = ((S ∩ T).card : ℝ) := by
  calc
    _ = ∑ i : Fin n, if i ∈ S ∩ T then (1 : ℝ) else 0 := by
      apply Finset.sum_congr rfl
      intro i _
      by_cases h : i ∈ S ∧ i ∈ T
      · simp [cutMatrix, h, h.1, h.2]
      · have h' : ¬(i ∈ T ∧ i ∈ S) := fun hp => h hp.symm
        simp [cutMatrix, h, h']
    _ = _ := by rw [Finset.sum_boole, Finset.filter_univ_mem]

/-- Fixed-cut concentration in the pairing model, including intersecting
sets S and T and the diagonal correction to the mean. -/
theorem pairing_cut_bernstein (hN : 1 < n * d) (heven : Even (n * d))
    (S T : Finset (Fin n)) (z : ℝ) (hz : 0 < z) :
    uniformPairingTail (fun p : Pairing (HalfEdge n d) =>
      pairingCut p S T - ((d : ℝ)^2 * ((S.card : ℝ) * T.card) -
        (d : ℝ) * (S ∩ T).card) / ((n : ℝ) * d - 1)) z ≤
      4 * Real.exp (-(z^2 / (128 * ((d : ℝ) / n * ((S.card : ℝ) * T.card) + z)))) := by
  have hn : 0 < (n : ℝ) := by
    have hn' : 0 < n := Nat.pos_of_ne_zero (fun h => by simp [h] at hN)
    exact_mod_cast hn'
  have hQ (i j : Fin n) : |cutMatrix S T i j| ≤ 1 := by
    rw [abs_of_nonneg (cutMatrix_range S T i j).1]
    exact (cutMatrix_range S T i j).2
  have hf : (∑ i, ∑ j, (cutMatrix S T i j)^2) ≤ (S.card : ℝ) * T.card := by
    rw [← cutMatrix_sum S T]
    exact Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => by
      rw [pow_two]
      exact mul_le_of_le_one_right (cutMatrix_range S T i j).1 (cutMatrix_range S T i j).2
  have h := pairing_matrix_bernstein hN heven (cutMatrix S T) (cutMatrix_symm S T)
    1 (by norm_num) hQ z hz
  have hcenter : matrixCenter n d (cutMatrix S T) = ((d : ℝ)^2 * ((S.card : ℝ) * T.card) -
      (d : ℝ) * (S ∩ T).card) / ((n : ℝ) * d - 1) := by
    rw [matrixCenter, cutMatrix_sum, cutMatrix_diag]
  have he : uniformPairingTail (fun p : Pairing (HalfEdge n d) =>
      matrixStatistic p (cutMatrix S T) - matrixCenter n d (cutMatrix S T)) z =
      uniformPairingTail (fun p : Pairing (HalfEdge n d) =>
        pairingCut p S T - ((d : ℝ)^2 * ((S.card : ℝ) * T.card) -
          (d : ℝ) * (S ∩ T).card) / ((n : ℝ) * d - 1)) z :=
    congrArg (fun f : Pairing (HalfEdge n d) → ℝ => uniformPairingTail f z)
      (funext fun p => congrArg₂ (· - ·) (matrixStatistic_cutMatrix p S T) hcenter)
  refine he.symm.le.trans (h.trans (mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr (neg_le_neg ?_)) (by norm_num)))
  have hpos : 0 < (d : ℝ) / n * (∑ i, ∑ j, (cutMatrix S T i j)^2) + z :=
    add_pos_of_nonneg_of_pos (mul_nonneg (by positivity)
      (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)) hz
  apply div_le_div_of_nonneg_left (sq_nonneg _) (by positivity)
  have hh := mul_le_mul_of_nonneg_left hf (show 0 ≤ (d : ℝ) / n by positivity)
  linarith only [hh]

end Pairing

/-- The fixed-degree simplicity bound required to condition the pairing
model. The lower bound is chosen before the size tends to infinity. -/
def PairingSimplicityLowerBound : Prop :=
  ∀ d : ℕ, 0 < d → ∃ α : ℝ, 0 < α ∧ ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
    Even (n * d) → d < n → α ≤ simplicityProbability d n

def PairingFailureVanishes (d : ℕ) (event : ∀ n, Graph n → Prop) : Prop :=
  ∀ η : ℝ, 0 < η → ∃ N : ℕ, ∀ n : ℕ, N ≤ n → Even (n * d) → d < n →
    simpleAndFailureProbability d n (event n) ≤ η

theorem highProbabilityDegree_of_pairing {d : ℕ} {event : ∀ n, Graph n → Prop}
    (hd : 0 < d) (hs : PairingSimplicityLowerBound) (hf : PairingFailureVanishes d event) :
    WithHighProbabilityDegree d event := by
  intro η hη
  obtain ⟨α, hα, Ns, hs⟩ := hs d hd
  obtain ⟨Nf, hf⟩ := hf (α * η) (mul_pos hα hη)
  refine ⟨max Ns Nf, fun n hn hp hd' => ?_⟩
  exact regularGraph_probability_of_pairing d n (event n) α η hα hη.le
    (hs n ((le_max_left _ _).trans hn) hp hd')
    (hf n ((le_max_right _ _).trans hn) hp hd')

/-- The graph-event conclusion follows from simplicity and a bound on the
joint failure of all graph estimates in the pairing model. -/
theorem random_regular_graph_estimates_of_pairing (hs : PairingSimplicityLowerBound)
    (hf : ∃ C₀ C₁ C₂ : ℝ, 0 < C₀ ∧ 0 < C₁ ∧ 0 < C₂ ∧ ∃ D : ℕ, 0 < D ∧
      ∀ d ≥ D, PairingFailureVanishes d fun _ G => RegularGraphEvent G d C₀ C₁ C₂) :
    RandomRegularGraphEstimates := by
  obtain ⟨C₀, C₁, C₂, h₀, h₁, h₂, D, hD, h⟩ := hf
  exact ⟨C₀, C₁, C₂, h₀, h₁, h₂, D, hD, fun d hd =>
    highProbabilityDegree_of_pairing (hD.trans_le hd) hs (h d hd)⟩

end
end P8Hardcore
