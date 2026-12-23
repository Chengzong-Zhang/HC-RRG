import Transition.SmallActivityAtom
import Transition.SmallActivityPath
namespace Transition.Local
open P8Hardcore Finset Real
noncomputable section
open Classical
set_option maxHeartbeats 600000
variable {V : Type} [Fintype V] (G : SimpleGraph V) (u : V → ℝ)
  {a q : ℝ}

theorem atom_lower (ha : 0 < a) (ha' : a ≤ 1) (hq : 0 < q)
    (hq' : q ≤ a/(1 + 1.05)) (hu : ∀ i, a ≤ u i ∧ u i ≤ 1.05)
    (X : State G) : q ^ Fintype.card V ≤ hardCore G u X := by
  have hp (i) := ha.trans_le (hu i).1
  have hw : a^Fintype.card V ≤ weight G u X := by
    refine (pow_le_pow_of_le_one ha.le ha' (card_le_univ X.val)).trans ?_
    rw [← prod_const]
    exact prod_le_prod (fun i _ => ha.le) (fun i _ => (hu i).1)
  have hz : partition G u ≤ (1+1.05)^Fintype.card V := by
    refine le_trans ?_ (Small.partition_le_power G 1.05 (by norm_num))
    exact sum_le_sum fun Y _ =>
      prod_le_prod (fun i _ => (hp i).le) (fun i _ => (hu i).2)
  refine (pow_le_pow_left₀ hq.le hq' _).trans ?_
  rw [div_pow,hardCore]
  exact div_le_div₀ (le_trans (pow_nonneg ha.le _) hw) hw
    (partition_pos G u (fun i => (hp i).le)) hz

def componentCost (q : ℝ) (k : ℕ) := 4 * k / (q ^ k)^2

theorem bounded_lsi (ha : 0 < a) (ha' : a ≤ 1) (hq : 0 < q)
    (hq' : q ≤ a/(1 + 1.05)) (hu : ∀ i, a ≤ u i ∧ u i ≤ 1.05) :
    ClassicalLSI G u (componentCost q (Fintype.card V)) := by
  intro f
  have hp (i) := ha.trans_le (hu i).1
  have hm : IsProbability (hardCore G u) := ⟨fun X => (hardCore_pos G u hp X).le,
    hardCore_sum G u fun i => (hp i).le⟩
  have hb := atom_lower G u ha ha' hq hq' hu
  have hδ := pow_pos hq (Fintype.card V)
  refine (entropy_sq_atom hm hδ hb f).trans
    ((mul_le_mul_of_nonneg_left (path_variance G u hp hδ hb f)
      (by positivity : 0 ≤ 4 / q ^ Fintype.card V)).trans_eq ?_)
  unfold componentCost
  ring

def lowerQ (d : ℕ) (a : ℝ) :=
  min (1/(1+1.05:ℝ)) (a/(1.05+(1+1.05:ℝ)^d))

theorem lowerQ_pos (d : ℕ) (ha : 0 < a) : 0 < lowerQ d a := by
  unfold lowerQ
  positivity

theorem lowerQ_le (d : ℕ) (ha : 0 < a) : lowerQ d a ≤ a/(1 + 1.05) := by
  refine (min_le_right _ _).trans (div_le_div_of_nonneg_left ha.le (by norm_num) ?_)
  linarith only [one_le_pow₀ (by norm_num : (1:ℝ) ≤ 1+1.05) (n:=d)]

theorem component_lsi (d : ℕ) (ha : 0 < a) (ha' : a ≤ 1)
    (hu : ∀ i, a ≤ u i ∧ u i ≤ 1.05) :
    ClassicalLSI G u (componentCost (lowerQ d a) (Fintype.card V)) :=
  bounded_lsi G u ha ha' (lowerQ_pos d ha) (lowerQ_le d ha) hu

end
end Transition.Local
#print axioms Transition.Local.component_lsi
