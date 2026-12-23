import Transition.EmpiricalCoverUpdate
import Transition.EmpiricalCoverBall
import Transition.EmpiricalReroot

namespace Transition.Empirical
open Classical P8Hardcore Finset Band SimpleGraph Part Local
noncomputable section
attribute [local instance high] Small.stateFintype
set_option maxHeartbeats 1500000

variable {V : Type} {d n : ℕ} {T : SimpleGraph V} {G : Graph n}
variable {N : V → Fin d → V} {o v : V} {π : Fin n → V → Fin n}

def goodRoot (G : Graph n) (r : ℕ) (i : Fin n) :=
  (G.induce (↑(ball G r i) : Set (Fin n))).IsAcyclic

def liftedTest (π : Fin n → V → Fin n) (v : V) (r : ℕ)
    (S : Finset V) (F : (↑S → Bool) → ℝ) (i j : Fin n) (X : State G) :=
  if goodRoot G r i ∧ j = π i v then F (readSpin S (coverSpin (π i) X)) else 0

theorem liftedTest_local (hN : TreePorts T N) (hπ : ∀ i, Covers N G (π i))
    (ho : ∀ i, π i o = i) {r : ℕ} {S : Finset V}
    (hS : ∀ w ∈ S, ∃ p : T.Walk o w, p.length ≤ r)
    (F : (↑S → Bool) → ℝ) (j : Fin n) :
    IsLocalTest G r (fun i => liftedTest π v r S F i j) := by
  intro i X Y hXY
  by_cases h : goodRoot G r i ∧ j = π i v
  · simp only [liftedTest,if_pos h]
    congr 1
    funext w
    obtain ⟨p,hp⟩ := hS w w.property
    have hclose := cover_path_close hN (hπ i) p hp
    rw [ho i] at hclose
    exact Bool.eq_iff_iff.mpr (by simpa [readSpin,coverSpin] using hXY (π i w.val) hclose)
  · simp only [liftedTest,if_neg h]

theorem liftedTest_bound {r : ℕ} {S : Finset V} (F : (↑S → Bool) → ℝ)
    (hF : ∀ x, 0 ≤ F x ∧ F x ≤ 1) (i j : Fin n) (X : State G) :
    |liftedTest π v r S F i j X| ≤ 1 := by
  unfold liftedTest
  split
  · rw [abs_of_nonneg (hF _).1]
    exact (hF _).2
  · simp

def coverResidual (N : V → Fin d → V) (π : Fin n → V → Fin n) (v : V)
    (z : ℝ) (S : Finset V) (F : (↑S → Bool) → ℝ) (X : State G) (i : Fin n) :=
  F (readSpin S (coverSpin (π i) X)) - resample N z v (F ∘ readSpin S) (coverSpin (π i) X)

theorem coverResidual_sum_good (hN : TreePorts T N) (hπ : ∀ i, Covers N G (π i))
    (ho : ∀ i, π i o = i) {r : ℕ} {S : Finset V}
    (hv : ∃ p : T.Walk o v, p.length ≤ r) (hS : ∀ w ∈ S, ∃ p : T.Walk o w, p.length ≤ r)
    {z : ℝ} (hz : 0 < z) (F : (↑S → Bool) → ℝ) (X : State G) (i : Fin n) :
    (∑ j ∈ ball G r i, residual (siteKernel G (fun _ => z))
      (liftedTest π v r S F i) j X) =
      if goodRoot G r i then coverResidual N π v z S F X i else 0 := by
  have hzero (j : Fin n) (h : ¬(goodRoot G r i ∧ j = π i v)) :
      residual (siteKernel G (fun _ => z)) (liftedTest π v r S F i) j X = 0 := by
    simp [residual,liftedTest,h,step]
  by_cases hi : goodRoot G r i
  · rw [if_pos hi,sum_eq_single (π i v)]
    · have ht := hi
      unfold goodRoot at ht
      rw [← ho i] at ht
      have h := cover_ball_inj hN (hπ i) o r ht
      have hinj (w : V) (hw : w ∈ S) (he : π i w = π i v) : w = v := h (hS w hw) hv he
      rw [coverResidual,cover_resample_eq (hπ i) hz v X S F hinj]
      have he : liftedTest π v r S F i (π i v) =
          (fun Y : State G => F (readSpin S (coverSpin (π i) Y))) := by
        funext Y
        simp [liftedTest,hi]
      rw [residual,he]
    · exact fun j _ hj => hzero j (fun h => hj h.2)
    · intro hn
      obtain ⟨p,hp⟩ := hv
      have hclose := cover_path_close hN (hπ i) p hp
      rw [ho i] at hclose
      exact (hn (mem_filter.mpr ⟨mem_univ _,hclose⟩)).elim
  · rw [if_neg hi]
    exact sum_eq_zero fun j _ => hzero j (fun h => hi h.1)

theorem coverResidual_abs_le {z : ℝ} (hz : 0 < z) {S : Finset V}
    (F : (↑S → Bool) → ℝ) (hF : ∀ x, 0 ≤ F x ∧ F x ≤ 1) (X : State G) (i : Fin n) :
    |coverResidual N π v z S F X i| ≤ 1 := by
  let p := z/(1+z)
  have hp₀ : 0 ≤ p := by dsimp [p]; positivity
  have hp₁ : p ≤ 1 := (div_le_one (by positivity : 0 < 1+z)).mpr (by linarith)
  let s := coverSpin (π i) X
  have h (x : Bool) : 0 ≤ F (readSpin S (Function.update s v x)) ∧
      F (readSpin S (Function.update s v x)) ≤ 1 := hF _
  have hr := add_nonneg (mul_nonneg (sub_nonneg.mpr hp₁) (h false).1)
    (mul_nonneg hp₀ (h (decide (Band.available N v s))).1)
  have hr' := add_le_add (mul_le_mul_of_nonneg_left (h false).2 (sub_nonneg.mpr hp₁))
    (mul_le_mul_of_nonneg_left (h (decide (Band.available N v s))).2 hp₀)
  simp only [mul_one, sub_add_cancel] at hr'
  change |F (readSpin S s) - ((1-p)*F (readSpin S (Function.update s v false)) +
    p*F (readSpin S (Function.update s v (decide (Band.available N v s)))))| ≤ 1
  exact abs_le.mpr ⟨by linarith [(hF (readSpin S s)).1],by linarith [(hF (readSpin S s)).2]⟩

end
end Transition.Empirical

#print axioms Transition.Empirical.coverResidual_sum_good
#print axioms Transition.Empirical.coverResidual_abs_le
