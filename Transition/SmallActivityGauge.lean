import Transition.Localization
import Mathlib.Combinatorics.SimpleGraph.Acyclic
namespace Transition.Local
open P8Hardcore Finset SimpleGraph
open scoped Sym2
noncomputable section
open Classical
variable {V : Type} [Fintype V] (G : SimpleGraph V)

def Signs (σ : V → ℝ) : Prop :=
  (∀ i, σ i ^ 2 = 1) ∧ ∀ i j, G.Adj i j → σ i * σ j = -1

/-- Enforce the signs one edge at a time. In a forest, flipping one side
of a bridge preserves every other constraint, including in disconnected graphs. -/
theorem forest_signs (ha : G.IsAcyclic) : ∃ σ, Signs G σ := by
  have aux (s : Finset (Sym2 V)) : ∃ σ : V → ℝ, (∀ i, σ i ^ 2 = 1) ∧
      ∀ i j, G.Adj i j → s(i,j) ∈ s → σ i * σ j = -1 := by
    induction s using Finset.induction_on with
    | empty => exact ⟨fun _ => 1, by simp, by simp⟩
    | @insert e s he ih =>
      obtain ⟨σ,hs,hσ⟩ := ih
      induction e using Sym2.ind with
      | _ a b =>
        by_cases hab : G.Adj a b
        · let H := G.deleteEdges {s(a,b)}
          have hno : ¬ H.Reachable a b :=
            (isBridge_iff.mp (isAcyclic_iff_forall_adj_isBridge.mp ha hab)).2
          let w (i : V) : ℝ := if H.Reachable a i then -(σ a * σ b) else 1
          have hw (i) : w i ^ 2 = 1 := by
            unfold w
            split <;> simp [mul_pow,hs]
          have hx : w a * σ a * (w b * σ b) = -1 := by
            have hyes : H.Reachable a a := Reachable.refl _
            simp only [w,if_pos hyes,if_neg hno]
            calc
              _ = -(σ a ^ 2 * σ b ^ 2) := by ring
              _ = _ := by rw [hs,hs,one_mul]
          refine ⟨fun i => w i * σ i,fun i => by rw [mul_pow,hw,hs,one_mul],?_⟩
          intro i j hij h
          rcases mem_insert.mp h with h|h
          · rcases Sym2.eq_iff.mp h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
            · exact hx
            · rwa [mul_comm]
          · have hn : s(i,j) ≠ s(a,b) := fun e => he (e ▸ h)
            have h' : H.Adj i j := deleteEdges_adj.mpr ⟨hij,hn⟩
            have heq : H.Reachable a i ↔ H.Reachable a j :=
              ⟨fun p => p.trans h'.reachable,fun p => p.trans h'.symm.reachable⟩
            have hw' : w i = w j := by simp only [w,heq]
            calc
              _ = w j ^ 2 * (σ i * σ j) := by dsimp only; rw [hw']; ring
              _ = _ := by rw [hw,hσ i j hij h,one_mul]
        · refine ⟨σ,hs,fun i j hij h => ?_⟩
          rcases mem_insert.mp h with h|h
          · rcases Sym2.eq_iff.mp h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
            · exact (hab hij).elim
            · exact (hab hij.symm).elim
          · exact hσ i j hij h
  obtain ⟨σ,hs,hσ⟩ := aux univ
  exact ⟨σ,hs,fun i j hij => hσ i j hij (mem_univ _)⟩

abbrev Field := V → State G → ℝ
def E (u : V → ℝ) (g : Field G) :=
  ∑ i, ∑ X, hardCore G u X * (u i * g i X ^ 2)
def K (u : V → ℝ) (g : Field G) :=
  fieldSum G u (polar G u g g)
def Legal (g : Field G) := ∀ i X, ¬ Available G X i → g i X = 0
def gauge (σ : V → ℝ) (g : Field G) : Field G := fun i X => σ i * |g i X|

omit [Fintype V] in
theorem gauge_legal {g : Field G} (hg : Legal G g) (σ : V → ℝ) : Legal G (gauge G σ g) := by
  intro i X h
  simp [gauge,hg _ _ h]

theorem gauge_E {σ : V → ℝ} (hσ : Signs G σ) (u : V → ℝ) (g : Field G) :
    E G u (gauge G σ g) = E G u g := by
  simp only [E,gauge,mul_pow,hσ.1,sq_abs,one_mul]

theorem gauge_K {σ : V → ℝ} (hσ : Signs G σ) (u : V → ℝ) (hu : ∀ i, 0 < u i)
    (g : Field G) : K G u (gauge G σ g) ≤ K G u g := by
  refine sum_le_sum fun i _ => sum_le_sum fun j _ => sum_le_sum fun X _ =>
    mul_le_mul_of_nonneg_left ?_ (hardCore_pos G u hu X).le
  unfold polar gauge
  by_cases he : i = j
  · subst j
    simp only [ite_true,← pow_two,mul_pow,hσ.1,sq_abs,one_mul]
    exact le_rfl
  rw [if_neg he,if_neg he]
  by_cases ha : G.Adj i j
  · rw [if_pos ha,if_pos ha]
    apply mul_le_mul_of_nonneg_left _ (mul_pos (hu i) (hu j)).le
    rw [mul_mul_mul_comm,hσ.2 i j ha,← abs_mul,neg_one_mul]
    exact neg_abs_le _
  rw [if_neg ha,if_neg ha]
  apply mul_le_mul_of_nonneg_left _ (mul_pos (hu i) (hu j)).le
  by_cases hj : Available G X j
  · simp only [birthGradient,dif_pos hj,← mul_sub,← pow_two,mul_pow,hσ.1,one_mul]
    have h := pow_le_pow_left₀ (abs_nonneg _)
      (abs_abs_sub_abs_le_abs_sub (g i (insertState G X j hj)) (g i X)) 2
    simpa only [sq_abs] using h
  · simp [birthGradient,hj]

end
end Transition.Local
