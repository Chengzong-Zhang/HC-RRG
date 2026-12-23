import Transition.RelaxedReady
import Transition.RelaxedRatio
import Transition.RelaxedNet
namespace Transition.Relaxed
open Real Filter P8Hardcore
noncomputable section
open Classical

variable {n d j : ℕ} {G : Graph n} {S : State G} {σ : Bool}
  {b β s η δ ε J ρ Y E : ℝ}

def MeshLayers (G : Graph n) (S : State G) (σ : Bool) (d : ℕ) (β J η E ρ : ℝ) :=
  ∀ b ∈ mesh d β, ∀ j : ℕ, (j:ℝ) ≤ J*N n d →
    H G S.val σ j (exp b) ≤ exp (N n d*E) * refMass S.val σ j (N n d) (b-j/N n d) ∧
    ∀ i < j, badMass G S.val σ i (N n d) η (b-j/N n d+((i:ℝ)+1)/N n d) ≤
      exp (-(N n d*ρ)) * refMass S.val σ i (N n d) (b-j/N n d)

theorem anchor_round (hN : 0 < N n d) (he : 1 ≤ N n d*ε) (hs : 0 ≤ s)
    (hm : S.val.card = ⌊(s-δ)*N n d⌋₊) (hδ : 0 ≤ δ) (hu : δ ≤ ε) :
    (S.val.card:ℝ) ≤ s*N n d ∧ |(S.val.card:ℝ) - N n d*s| ≤ 2*N n d*ε := by
  have hup : (S.val.card:ℝ) ≤ s*N n d := by
    rw [hm]
    exact (Nat.cast_le.mpr (Nat.floor_mono
      (mul_le_mul_of_nonneg_right (sub_le_self s hδ) hN.le))).trans (Nat.floor_le (by positivity))
  refine ⟨hup,?_⟩
  rw [abs_of_nonpos (sub_nonpos.mpr (hup.trans_eq (mul_comm _ _))),hm]
  linarith [Nat.lt_floor_add_one ((s-δ)*N n d),mul_le_mul_of_nonneg_left hu hN.le]

theorem mesh_transfer (hd : 0 < d) (hs : 0 ≤ s) (hr : Ready n d ε η)
    (hm : S.val.card = ⌊(s-δ)*N n d⌋₊) (hδ : 0 ≤ δ) (hu : δ ≤ ε)
    (hη : 0 ≤ η) (he : 6*η ≤ 1/2) (hJ : J ≤ 1)
    (hρ : 12*J*η+ε ≤ ρ) (hY : 12*J*η+ε ≤ Y) (hE : E ≤ Y)
    (hint : (2+2*s)*(1/d) ≤ ε)
    (hmsh : MeshLayers G S σ d β J η E ρ)
    (hb : 0 ≤ b) (hβ : b ≤ β) (hj : (j:ℝ) ≤ J*N n d) :
    0 < W G S σ j (exp b) ∧
    |Real.log (W G S σ j (exp b)) / N n d -
      layerProfile d s (if σ then 1 else 0) (j/N n d) b| ≤ Y+4*ε := by
  have hn := hr.1
  letI : NeZero n := ⟨hn.ne'⟩
  have hp : 0 < N n d := by unfold N; positivity
  have hj' := hj.trans (mul_le_of_le_one_left hp.le hJ)
  obtain ⟨h1,h2,h3,h4,h5⟩ := small_errors hd hr hj'
  obtain ⟨hm',hm''⟩ := anchor_round hp h1 hs hm hδ hu
  obtain ⟨x,hx,hb'⟩ := mesh_cover hd hb hβ
  obtain ⟨hup,hbad⟩ := hmsh x hx j hj
  have ht : (S.val.card:ℝ)/(8*(N n d)^2) ≤ η := by
    have h := Finset.card_le_univ S.val
    rw [Fintype.card_fin] at h
    exact le_trans (div_le_div_of_nonneg_right (Nat.cast_le.mpr h) (by positivity)) h5
  have hc := mul_le_mul_of_nonneg_right hj hη
  have hmargin : 2*(j:ℝ) ≤ exp (N n d*ρ-2*j*(6*η)) :=
    h4.trans (exp_le_exp.mpr (by linarith [mul_le_mul_of_nonneg_left hρ hp.le]))
  obtain ⟨hw,hh⟩ := log_sandwich G S σ (s:=s) hn hd ht hη he hmargin hbad hup
  have hlow := hh (N n d*Y) (by linarith [mul_le_mul_of_nonneg_left hY hp.le])
    (mul_le_mul_of_nonneg_left hE hp.le)
  have ha := (div_le_one hp).mpr hj'
  have hx' : |Real.log (W G S σ j (exp x)) / N n d -
      layerProfile d s (if σ then 1 else 0) (j/N n d) x| ≤ Y+3*ε := by
    rw [div_sub' hp.ne',abs_div,abs_of_pos hp,div_le_iff₀ hp]
    have h := mul_le_of_le_one_right (abs_nonneg ((S.val.card:ℝ)-N n d*s)) ha
    linarith
  obtain ⟨hy,hz⟩ := interpolate G S σ d hs (by positivity) hp j b x hb' hw hx'
  have hl := (div_le_iff₀ hp).mpr (show (j:ℝ)+S.val.card ≤ (1+s)*N n d by linarith)
  have hcost := mul_le_mul_of_nonneg_right
    (show ((j:ℝ)+S.val.card)/N n d+(j/N n d+s) ≤ 2+2*s by linarith)
    (by positivity : 0 ≤ 1/(d:ℝ))
  exact ⟨hy,hz.trans (by linarith)⟩
end
end Transition.Relaxed
