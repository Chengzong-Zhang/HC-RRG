import Transition.EscapeGrid
import Transition.EscapePoint

namespace Transition.EscapeMarks
noncomputable section
open Real Finset Classical Filter
variable {n d : ℕ}

theorem pairing_split (A B C : Pairing n d → Prop)
    (h : ∀ p, A p → B p ∨ C p) :
    uniformFunctionPairingProb n d A ≤
    uniformFunctionPairingProb n d B + uniformFunctionPairingProb n d C := by
  simp only [pairingProb_as_mean,← add_div,← sum_add_distrib]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  apply sum_le_sum
  intro p _
  split_ifs with ha hb hc <;> norm_num
  have hor := h p
  tauto

def defect (S B : Finset (Fin n)) (D : Test d) (θ : ℝ) (p : Pairing n d) :=
  Eligible S B d ∧ noInternalPairs S p ∧ noInternalPairs B p ∧ pointFail S B D θ p

def gridFail (d n : ℕ) (p : Pairing n d) :=
  ∃ θ ∈ grid d, ∃ D ∈ (univ : Finset (Test d)), ∃ S ∈ region n d,
    ∃ B ∈ region n d, defect S B D θ p

theorem point_cost (r : BirthDegree d) (hn : 0 < n)
    (S B : Finset (Fin n)) (D : Test d) {θ : ℝ} (hθ : θ ∈ grid d) :
    uniformFunctionPairingProb n d (defect S B D θ) ≤ 3*pointBound d n := by
  by_cases e : Eligible S B d
  swap
  · rw [paired_zero (fun _ h => e h.1)]
    unfold pointBound
    positivity
  obtain ⟨ht,hu⟩ := grid_bounds r hθ
  refine le_trans (pairing_split _ _ _ ?_) (le_trans
    (add_le_add (first_bad S B r hn e) (exposed_bad S B r hn e D ht hu)) (le_of_eq (by ring)))
  rintro p ⟨_,hp,hq,hf⟩
  by_cases hg : firstGood B true (z d) (observe S B true p)
  · exact Or.inr ⟨hp,hg,hf⟩
  · exact Or.inl ⟨hq,hg⟩

def countFactor (d : ℕ) := 3*((grid d).card:ℝ)*Fintype.card (Test d)

theorem grid_cost (r : BirthDegree d) (hn : 0 < n) :
    uniformFunctionPairingProb n d (gridFail d n) ≤
    countFactor d * (((n:ℝ)*d+1)^(d+2)*exp (-(4*L d^2/d)*n)) := by
  let R := region n d
  let D := (univ : Finset (Test d))
  let q := 3*pointBound d n
  let a : ℝ := R.card
  have h := union_fixed (grid d)
    (fun θ p => ∃ i ∈ D, ∃ S ∈ R, ∃ B ∈ R, defect S B i θ p) (q:=D.card*(a*(a*q)))
    (fun θ ht => union_fixed D (fun i p => ∃ S ∈ R, ∃ B ∈ R, defect S B i θ p)
      (q:=a*(a*q)) (fun i _ => union_fixed R (fun S p => ∃ B ∈ R, defect S B i θ p)
        (q:=a*q) (fun S _ => union_fixed R (fun B => defect S B i θ) (q:=q)
          (fun B _ => point_cost r hn S B i ht))))
  have hq : 0 ≤ q := by unfold q pointBound; positivity
  have ha : 0 ≤ a := Nat.cast_nonneg _
  have hb : a ≤ exp (3*L d^2*N n d) := region_bound r n
  let k := ((grid d).card:ℝ)*D.card
  have hk : 0 ≤ k := by unfold k; positivity
  refine h.trans ?_
  calc
    _ = k*((a*a)*q) := by unfold k; ring
    _ ≤ k*((exp (3*L d^2*N n d)*exp (3*L d^2*N n d))*q) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
        (mul_le_mul hb hb ha (exp_nonneg _)) hq) hk
    _ = _ := by
      have he : exp (3*L d^2*N n d)*exp (3*L d^2*N n d)*exp (-lossRate d*n) =
          exp (-(4*L d^2/d)*n) := by
        rw [← exp_add,← exp_add]
        unfold lossRate N
        congr 1
        ring
      unfold k D q pointBound countFactor
      rw [card_univ,← he]
      ring

theorem grid_negligible (r : BirthDegree d) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, uniformFunctionPairingProb n d (gridFail d n) ≤ ε := by
  have hc : 0 ≤ countFactor d := by unfold countFactor; positivity
  have hd := r.hd
  have hl : 0 < L d := by linarith [r.hL]
  have hpos : 0 < countFactor d+1 := by positivity
  have ha : 0 < 4*L d^2/d := by positivity
  filter_upwards [eventually_gt_atTop (0:ℕ),Vacancy.degree_decay d (d+2) ha
    (div_pos hε hpos)] with n hn hb
  refine (grid_cost r hn).trans ?_
  rw [mul_comm]
  exact (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one)
    (by positivity : 0 ≤ ((n:ℝ)*d+1)^(d+2)*exp (-(4*L d^2/d)*n))).trans
    ((le_div_iff₀ hpos).mp hb)

end
end Transition.EscapeMarks
#print axioms Transition.EscapeMarks.grid_negligible
