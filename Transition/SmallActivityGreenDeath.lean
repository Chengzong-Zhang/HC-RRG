import Transition.SmallActivityGreenCompat
import Transition.SmallActivityGreenBlocks
import Transition.SmallActivityLemma91
namespace Transition.Green
open P8Hardcore Finset Real Local
noncomputable section
open Classical
set_option maxHeartbeats 850000
variable {V : Type} [Fintype V] (G : SimpleGraph V) (u σ : V → ℝ)
open scoped Compat

theorem reverse_square {S : Type} [Fintype S] (μ : S → ℝ) (hμ : ∀ X, 0 ≤ μ X)
    (f g : S → ℝ) :
    (√(normSq μ f) - √(normSq μ g))^2 ≤ normSq μ (fun X => f X-g X) := by
  have hp (h : S → ℝ) : 0 ≤ normSq μ h :=
    sum_nonneg fun X _ => mul_nonneg (hμ X) (sq_nonneg _)
  have hc : (mean μ (fun X => f X * g X))^2 ≤ normSq μ f * normSq μ g := by
    have hh := sum_mul_sq_le_sq_mul_sq univ (fun X => √(μ X)*f X) (fun X => √(μ X)*g X)
    have he (X) : √(μ X)*f X * (√(μ X)*g X) = μ X*(f X*g X) := by
      rw [mul_mul_mul_comm,← sq,sq_sqrt (hμ X)]
    simp only [he,mul_pow,sq_sqrt (hμ _)] at hh
    exact hh
  have hb : mean μ (fun X => f X * g X) ≤ √(normSq μ f)*√(normSq μ g) := by
    rw [← sqrt_mul (hp f)]
    exact (le_abs_self _).trans (by rw [← sqrt_sq_eq_abs];exact sqrt_le_sqrt hc)
  have he : normSq μ (fun X => f X-g X) =
      normSq μ f - 2 * mean μ (fun X => f X * g X) + normSq μ g := by
    simp only [normSq,mean,mul_sum,← sum_sub_distrib,← sum_add_distrib]
    exact sum_congr rfl fun _ _ => by ring
  rw [he,sub_sq,sq_sqrt (hp f),sq_sqrt (hp g)]
  linarith only [hb]

variable {G} {B C : Finset V}

theorem block_erase (X : State (blockGraph G B)) (i : ↥B) :
    (blockStateEquiv G B (eraseState _ X i)).val.val =
      (blockStateEquiv G B X).val.val.erase i.val := by
  change (X.val.erase i).map (Function.Embedding.subtype (· ∈ B)) = _
  ext j
  rw [mem_map,mem_erase]
  constructor
  · rintro ⟨k,hk,rfl⟩
    exact ⟨fun he => (mem_erase.mp hk).1 (Subtype.ext he),
      mem_map.mpr ⟨k,(mem_erase.mp hk).2,rfl⟩⟩
  rintro ⟨hne,hj⟩
  obtain ⟨k,hk,rfl⟩ := mem_map.mp hj
  exact ⟨k,mem_erase.mpr ⟨fun he => hne (congrArg Subtype.val he),hk⟩,rfl⟩

theorem glue_erase (s : Split G B C) (X : State (blockGraph G B)) (Y : State (blockGraph G C))
    (i : ↥B) : glue s (eraseState _ X i) Y = eraseState G (glue s X Y) i.val := by
  apply Subtype.ext
  change _ = (glue s X Y).val.erase i.val
  rw [glue_val,glue_val,block_erase]
  have hn : i.val ∉ (blockStateEquiv G C Y).val.val :=
    fun h => disjoint_left.mp s.disjoint i.property ((blockStateEquiv G C Y).property h)
  ext j
  by_cases hj : j = i.val <;> simp [hj,hn]

def rootC (s : Split G B C) (f : State G → ℝ) (X : State (blockGraph G B)) :=
  √(normSq (hardCore (blockGraph G C) (u ∘ Subtype.val)) (fun Y => f (glue s X Y)))

theorem root_contract (s : Split G B C) (hu : ∀ i, 0 < u i) (f : State G → ℝ) (i : ↥B) :
    mean (hardCore (blockGraph G B) (u ∘ Subtype.val))
      (deathAt (blockGraph G B) (rootC u s f) i) ≤ mean (hardCore G u) (deathAt G f i.val) := by
  rw [split_mean_product s u]
  refine sum_le_sum fun X _ => mul_le_mul_of_nonneg_left ?_
    (hardCore_pos (blockGraph G B) (u ∘ Subtype.val) (fun i => hu i.val) X).le
  dsimp only [deathAt,rootC]
  simp_rw [glue_erase s]
  exact reverse_square _ (fun Y => (hardCore_pos (blockGraph G C) (u ∘ Subtype.val) (fun j => hu j.val) Y).le)
    (fun Y => f (glue s X Y)) (fun Y => f (eraseState G (glue s X Y) i.val))
end
end Transition.Green
#print axioms Transition.Green.root_contract