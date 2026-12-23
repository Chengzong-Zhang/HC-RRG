import Transition.SmallActivityGreenCompat
import Transition.SmallActivityGreenDeath
import Transition.SmallActivityGreenBlockSum
import Transition.SmallActivityGreenPseudo
namespace Transition.Green
open P8Hardcore Finset Real Local
noncomputable section
open Classical
set_option maxHeartbeats 850000
variable {V : Type} [Fintype V] (G : SimpleGraph V) (u σ : V → ℝ)
open scoped Compat
variable {G} {B C : Finset V}

theorem root_square (s : Split G B C) (hu : ∀ i, 0 < u i) (f : State G → ℝ)
    (X : State (blockGraph G B)) :
    rootC u s f X ^ 2 = mean (hardCore (blockGraph G C) (u ∘ Subtype.val))
      (fun Y => f (glue s X Y)^2) :=
  sq_sqrt (sum_nonneg fun Y _ => mul_nonneg
    (hardCore_pos (blockGraph G C) (u ∘ Subtype.val) (fun i => hu i.val) Y).le (sq_nonneg _))

theorem chain (s : Split G B C) (hu : ∀ i, 0 < u i) (f : State G → ℝ) :
    phiEnt (hardCore G u) (fun Z => f Z ^ 2) =
      phiEnt (hardCore (blockGraph G B) (u ∘ Subtype.val)) (fun X => rootC u s f X ^ 2) +
      mean (hardCore (blockGraph G B) (u ∘ Subtype.val)) (fun X =>
        phiEnt (hardCore (blockGraph G C) (u ∘ Subtype.val)) (fun Y => f (glue s X Y)^2)) := by
  unfold phiEnt
  rw [split_mean_product s u,split_mean_product s u (fun Z => f Z^2)]
  simp only [root_square u s hu,mean,mul_sub,sum_sub_distrib]
  ring

theorem product_energy (s : Split G B C) (hu : ∀ i, 0 < u i) (f : State G → ℝ) :
    birthEnergy (blockGraph G B) (u ∘ Subtype.val) (rootC u s f) +
      mean (hardCore (blockGraph G B) (u ∘ Subtype.val)) (fun X =>
        birthEnergy (blockGraph G C) (u ∘ Subtype.val) (fun Y => f (glue s X Y))) ≤
      birthEnergy G u f := by
  rw [← death_eq G u hu,split_sum s,← death_eq (blockGraph G B) (u ∘ Subtype.val) (fun i => hu i.val)]
  refine add_le_add (sum_le_sum fun i _ => root_contract u s hu f i) (le_of_eq ?_)
  have hd (X : State (blockGraph G B)) (i : ↥C) (Y : State (blockGraph G C)) :
      deathAt (blockGraph G C) (fun Z => f (glue s X Z)) i Y =
        deathAt G f i.val (glue s X Y) := by
    unfold deathAt
    dsimp only
    rw [glue_swap s X (eraseState _ Y i),glue_erase,← glue_swap s X Y]
  simp_rw [← death_eq (blockGraph G C) (u ∘ Subtype.val) (fun i => hu i.val)]
  have he (i : ↥C) := split_mean_product s u (deathAt G f i.val)
  simp_rw [he]
  simp only [mean,hd,mul_sum]
  rw [sum_comm]

theorem split_lsi (s : Split G B C) (hu : ∀ i, 0 < u i)
    {K : ℝ} (hK : 0 ≤ K)
    (hB : ClassicalLSI (blockGraph G B) (u ∘ Subtype.val) K)
    (hC : ClassicalLSI (blockGraph G C) (u ∘ Subtype.val) K) :
    ClassicalLSI G u K := by
  intro f
  rw [chain u s hu]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (product_energy u s hu f) hK)
  rw [mul_add]
  refine add_le_add (hB _) ?_
  unfold mean
  rw [mul_sum]
  refine sum_le_sum fun X _ => ?_
  rw [mul_left_comm K]
  exact mul_le_mul_of_nonneg_left (hC _) (hardCore_pos (blockGraph G B) (u ∘ Subtype.val) (fun i => hu i.val) X).le

theorem uniform_pseudo_lsi {d : ℕ} {a : ℝ} (hd : 3 ≤ d) (ha : 0 < a) (ha' : a ≤ 1) :
    ∃ K : ℝ, 0 < K ∧ ∀ (T : Type) [Fintype T] (H : SimpleGraph T), Pseudoforest H →
      DegreeLE H d → ∀ v : T → ℝ, (∀ i, a ≤ v i ∧ v i ≤ 1.05) → ClassicalLSI H v K := by
  obtain ⟨K,hK,h⟩ := uniform_lsi hd ha ha'
  refine ⟨K,hK,?_⟩
  intro T hT H hp
  refine induction_pseudo H hp (fun S _ J => DegreeLE J d →
    ∀ w : S → ℝ, (∀ i, a ≤ w i ∧ w i ≤ 1.05) → ClassicalLSI J w K)
    (fun _ _ J hs hj => h _ J hj hs) ?_
  intro S hS J B C s hB hC hj w hw
  exact split_lsi w s (fun i => ha.trans_le (hw i).1) hK.le
    (hB (degree_comap J _ Subtype.val_injective hj) _ (fun i => hw i.val))
    (hC (degree_comap J _ Subtype.val_injective hj) _ (fun i => hw i.val))
end
end Transition.Green
#print axioms Transition.Green.uniform_pseudo_lsi