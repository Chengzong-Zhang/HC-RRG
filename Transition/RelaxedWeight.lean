import Transition.RelaxedProfile
namespace Transition.Relaxed
open P8Hardcore Finset
noncomputable section
open Classical
variable {V : Type} [Fintype V] (G : SimpleGraph V) (S : State G) (σ : Bool)

def hits (B : Finset V) := S.val.filter fun i => ∃ k ∈ B, G.Adj i k

theorem hits_add_free (B : Finset V) :
    (hits G S B).card + (freeSites G S.val B).card = S.val.card := by
  have h : freeSites G S.val B = S.val.filter fun i => ¬ ∃ k ∈ B, G.Adj i k := by
    ext i
    simp [freeSites]
  rw [h,hits,filter_card_add_filter_neg_card_eq_card]

/-- Exterior-layer profile exactly as defined in §4. -/
def W (j : ℕ) (z : ℝ) :=
  ∑ B ∈ layers G S.val σ j, z ^ j * ((1+z)⁻¹) ^ (hits G S B).card

theorem W_eq (j : ℕ) {z : ℝ} (hz : 0 < 1 + z) :
    W G S σ j z = z^j * H G S.val σ j z / (1+z)^S.val.card := by
  rw [W,H,mul_sum,sum_div]
  refine sum_congr rfl fun B _ => ?_
  rw [← hits_add_free G S B,pow_add,inv_pow,← div_eq_mul_inv]
  have h1 := pow_pos hz (hits G S B).card
  have h2 := pow_pos hz (freeSites G S.val B).card
  field_simp
  ring

theorem W_layer (M : SimpleGraph V) (hr : edgeRule G S σ M) (j : ℕ) {z : ℝ} (hz : 0 < 1+z) :
    W G S σ j z = layerWeight G S M j z / (1+z)^S.val.card := by
  rw [W_eq G S σ j hz,layer_formula G S σ M hr]

theorem W_zero (z : ℝ) : W G S σ 0 z = 1 := by
  have he : layers G S.val σ 0 = {∅} := by
    ext B
    simp only [layers,mem_filter,mem_univ,true_and,card_eq_zero,mem_singleton]
    refine ⟨fun h => h.1,?_⟩
    rintro rfl
    simp [SimpleGraph.isIndepSet_iff]
  simp [W,he,hits]

theorem W_nonneg (j : ℕ) {z : ℝ} (hz : 0 ≤ z) : 0 ≤ W G S σ j z :=
  sum_nonneg fun _ _ => by positivity
end
end Transition.Relaxed
