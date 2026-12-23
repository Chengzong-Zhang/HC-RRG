import Transition.SmallActivityBridgeLimitDB
namespace Transition.Table
noncomputable section
open Classical P8Hardcore Finset Filter
open scoped Topology
set_option maxHeartbeats 1000000
variable {V : Type} {B : ℝ}
open Spread Local Band Empirical MeasureTheory
variable {m d : ℕ} {G : Graph m} {W : Type} [Fintype W] {N : V → Fin d → V}
  {p : W → ℝ} {π : W → V → Fin m} {o : V} {w : ℝ} {g : Field G} {R : State G → ℝ}
open SimpleGraph
variable {T : SimpleGraph V} {S : Finset V} {k : ℕ}

def changeCost (N : V → Fin d → V) (o j : V) (x : Record V) :=
  freeIndicator N j x * (x.2 o [j] - x.2 o [])^2

def changeSum (N : V → Fin d → V) (o : V) (S : Finset V) (x : Record V) :=
  ∑ j ∈ S, changeCost N o j x

theorem change_continuous (N : V → Fin d → V) (o : V) (S : Finset V) :
    Continuous (changeSum N o S) := by
  apply continuous_finset_sum
  intro i _
  exact (free_continuous N i).mul (by fun_prop)

theorem change_bound (N : V → Fin d → V) (o : V) (S : Finset V) {x : Record V}
    (h : Bounded B x) :
    changeSum N o S x ≤ S.card * (2*B)^2 := by
  have he (j : V) : |x.2 o [j] - x.2 o []| ≤ 2*B :=
    (abs_sub _ _).trans ((add_le_add (h o [j]) (h o [])).trans_eq (two_mul B).symm)
  rw [← nsmul_eq_mul,← sum_const]
  refine sum_le_sum fun j _ => ?_
  unfold changeCost freeIndicator
  split
  · rw [one_mul,← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (he j) 2
  rw [zero_mul]
  exact sq_nonneg _

theorem change_good {ρ : V → Fin m} (hN : TreePorts T N) (hρ : Covers N G ρ)
    (hk : 1 ≤ k) (hS : ∀ j ∈ S, ∃ q : T.Walk o j, q.length ≤ k)
    (hs : ∀ j ∈ S, o ≠ j ∧ ¬ T.Adj o j) (hroot : goodRoot G k (ρ o))
    (g : Field G) (R : State G → ℝ) (w : ℝ) (X : State G) :
    w^2 * changeSum N o S (record G g R ρ X) ≤
      ∑ i, rootedDiff G (fun _ => w) g R k X (ρ o) i := by
  have hin := cover_ball_inj hN hρ o k hroot
  have hs' : Set.InjOn ρ S := fun i hi j hj he => hin (hS i hi) (hS j hj) he
  let f := rootedDiff G (fun _ => w) g R k X (ρ o)
  refine le_trans (b:=∑ i ∈ S.image ρ, f i) ?_
    (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun i _ _ => ?_))
  · rw [sum_image hs',changeSum,mul_sum]
    refine le_of_eq (sum_congr rfl fun i hi => ?_)
    obtain ⟨q,hq⟩ := hS i hi
    have hne : ρ o ≠ ρ i := fun he => (hs i hi).1
      (hin ⟨Walk.nil,by simp⟩ (hS i hi) he)
    have hna : ¬ G.Adj (ρ o) (ρ i) := by
      intro hh
      obtain ⟨j,hj⟩ := hρ.onto o _ hh
      have hji : N o j = i :=
        hin ⟨(hN.adj o j).toWalk,by simpa [Adj.toWalk] using hk⟩ (hS i hi) hj
      exact (hs i hi).2 (hji ▸ hN.adj o j)
    have hcl := cover_path_close hN hρ q hq
    unfold f
    rw [rootedDiff,if_pos ⟨hcl,hne,hna⟩,
      changeCost,freeIndicator,legal_record G hρ]
    by_cases hh : Available G X (ρ i)
    · rw [if_pos hh,dif_pos hh,one_mul,sq w]
      change _ * (Spread.z G g R _ (toggle G X (ρ i)) - _) ^ 2 = _
      rw [toggle_insert G hh]
      rfl
    rw [if_neg hh,dif_neg hh,zero_mul,mul_zero]
  · unfold f rootedDiff
    split_ifs
    · exact mul_nonneg (mul_self_nonneg _) (sq_nonneg _)
    all_goals exact le_rfl
end
end Transition.Table
#print axioms Transition.Table.change_good