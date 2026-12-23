import Transition.SmallActivityLayer
import Transition.SmallActivityBounded
namespace Transition.Local
open P8Hardcore Finset Real Filter
noncomputable section
open Classical
set_option maxHeartbeats 600000
variable {n k : ℕ} {α c : ℝ}

theorem layer_top (F : Finset (Fin n) → ℝ) : layerMean F n = F univ := by
  have hh : layer n n = {univ} := by
    simpa only [card_univ,Fintype.card_fin] using powersetCard_self (univ : Finset (Fin n))
  simp [layerMean,hh]

theorem step_growth {d L U r : ℝ} (hd : 2*c < d) (hc : 0 < c)
    (hr : c ≤ r*(d-c)) (h : (d-c)*U ≤ d*L) (hu : 0 ≤ U) :
    U ≤ exp r * L := by
  have hd' : 0 < d-c := by linarith
  have hd0 : 0 < d := by linarith
  have hl := nonneg_of_mul_nonneg_right ((mul_nonneg hd'.le hu).trans h) hd0
  apply le_of_mul_le_mul_left _ hd'
  refine h.trans ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right
    (by linarith only [hr,mul_le_mul_of_nonneg_left (add_one_le_exp r) hd'.le]) hl

theorem layers_geometric (F : Finset (Fin n) → ℝ) (hf : 0 ≤ F univ)
    (hc : 0 < c) (ha : 0 < α) (ha' : α ≤ 1) (hn : 2*c < α*n)
    (h : ∀ B : Finset (Fin n), (B.card - c) * F B ≤ ∑ i ∈ B, F (B.erase i)) :
    F univ ≤ exp (2*c/α) * layerMean F ⌈α*n⌉₊ := by
  let k := ⌈α*n⌉₊
  let r := 2*c/(α*n)
  have hn' : (0:ℝ) < n := pos_of_mul_pos_right (by linarith : 0 < α*n) ha.le
  have hr : 0 < r := by dsimp [r]; positivity
  have hk : k ≤ n := Nat.ceil_le.mpr (mul_le_of_le_one_left (Nat.cast_nonneg n) ha')
  have bound (j : ℕ) (hj : k ≤ j) (hj' : j ≤ n) :
      F univ ≤ exp (((n:ℝ)-j)*r) * layerMean F j := by
    revert hj
    induction hj' using Nat.decreasingInduction with
    | self => intro; simp [layer_top]
    | of_succ j hj' ih =>
      intro hj
      have hi := ih (Nat.le_succ_of_le hj)
      have hu := nonneg_of_mul_nonneg_right (hf.trans hi) (exp_pos _)
      have ht : α*n ≤ (j:ℝ) := (Nat.le_ceil _).trans (Nat.cast_le.mpr hj)
      have hs : c ≤ r * ((j:ℝ)+1-c) := by
        dsimp [r]
        rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity : 0 < α*(n:ℝ))]
        nlinarith only [mul_lt_mul_of_pos_left hn hc,mul_le_mul_of_nonneg_left ht hc.le,hc]
      have hm := step_growth (by linarith only [ht,hn]) hc hs
        (layer_step F hj' (fun B _ => h B)) hu
      refine hi.trans ((mul_le_mul_of_nonneg_left hm (exp_pos _).le).trans_eq ?_)
      rw [← mul_assoc,← exp_add]
      push_cast
      ring_nf
  have hh := bound k le_rfl hk
  have hl := nonneg_of_mul_nonneg_right (hf.trans hh) (exp_pos _)
  refine hh.trans (mul_le_mul_of_nonneg_right (exp_le_exp.mpr ?_) hl)
  calc
    _ ≤ (n:ℝ)*r := mul_le_mul_of_nonneg_right (sub_le_self _ (Nat.cast_nonneg k)) hr.le
    _ = _ := by dsimp [r]; field_simp; ring

theorem top_loss (G : Graph n) (μ f : State G → ℝ) (hp : IsProbability μ) :
    blockLoss G μ f univ = phiEnt μ (fun X => (f X)^2) := by
  have he : condSq G μ f univ = fun _ => mean μ (fun X => (f X)^2) := by
    funext X
    have hh (Y : State G) : Y.val \ univ = ∅ := by ext i; simp
    simp [condSq,extFiber,mean,hp.2,hh]
  rw [blockLoss,he]
  have hz (x : ℝ) : phiEnt μ (fun _ => x) = 0 := by
    simp only [phiEnt,mean,← sum_mul,hp.2,one_mul,sub_self]
  rw [hz,sub_zero]

/-- Single-coordinate entropy loss in every residual block. -/
def Reveal (G : Graph n) (μ f : State G → ℝ) (c : ℝ) : Prop :=
  ∀ B : Finset (Fin n),
    (∑ i ∈ B, (blockLoss G μ f B - blockLoss G μ f (B.erase i))) ≤ c * blockLoss G μ f B

theorem block_reveal (G : Graph n) (μ f : State G → ℝ) (hp : IsProbability μ)
    (hc : 0 < c) (ha : 0 < α) (ha' : α ≤ 1) (hn : 2*c < α*n) (h : Reveal G μ f c) :
    phiEnt μ (fun X => (f X)^2) ≤ exp (2*c/α) * layerMean (blockLoss G μ f) ⌈α*n⌉₊ := by
  rw [← top_loss G μ f hp]
  refine layers_geometric _ ?_ hc ha ha' hn ?_
  · rw [top_loss G μ f hp]
    refine le_trans ?_ (Small.entropy_variance hp (f:=fun X => (f X)^2) (fun _ => sq_nonneg _))
    unfold variance mean
    apply sum_nonneg
    intro X _
    exact mul_nonneg (hp.1 X) (sq_nonneg _)
  · intro B
    have hb := h B
    rw [sum_sub_distrib,sum_const,nsmul_eq_mul] at hb
    linarith only [hb]

end
end Transition.Local
#print axioms Transition.Local.block_reveal
