import Transition.EscapeDrift

namespace Transition.EscapeMarks
noncomputable section
open Real Finset Classical Filter P8Hardcore
variable {n d : ℕ} {w s β : ℝ} (G : Graph n) (S B : Finset (Fin n))

structure EscapeData (G : Graph n) (S : Finset (Fin n)) (d : ℕ) (w s β : ℝ) : Prop where
  r : SharpDegree d
  hn : 0 < n
  precise : Precise d n
  degree : ∀ i, (G.neighborSet i).ncard ≤ d
  hs : Scale d s
  turn : Turn d s β
  hw : power d (-0.01) ≤ w
  hu : w ≤ exp (β-power d (-0.2))
  hb : BirthConclusion d n G
  hr : RestConclusion d s n G
  ind : G.IsIndepSet (S : Set (Fin n))
  hm : ⌊(s-(d:ℝ)^(-0.33:ℝ))*N n d⌋₊ ≤ S.card
  size : (S.card:ℝ) ≤ 2*L d*N n d
  sharp : (S.card:ℝ) ≤ (s+eps d)*N n d

variable {G S B}

theorem EscapeData.pos (a : EscapeData G S d w s β) : 0 < w := by
  have hd := a.r.hd
  exact lt_of_lt_of_le (by unfold power; positivity) a.hw

theorem EscapeData.upper (a : EscapeData G S d w s β) : w ≤ 1.05 :=
  a.hu.trans ((exp_le_exp.mpr ((sub_le_self β (by unfold power; positivity)).trans
    a.turn.2.1.le)).trans_eq (exp_log (by norm_num)))

theorem EscapeData.drift (a : EscapeData G S d w s β)
    (hB : G.IsIndepSet (B : Set (Fin n))) (hSB : Disjoint S B)
    (hb : (B.card:ℝ) ≤ 0.02*L d*N n d) :
    deaths (weighted G S w d) B - w*births G S w (weighted G S w d) B ≤ -gain d*n := by
  have hn := a.hn
  have hd := a.r.hd
  have hN : 0 < N n d := by unfold N; positivity
  let x := data G S B w d
  obtain ⟨k,hk⟩ := violation G S B a.r hn a.hs a.turn a.hw a.hu a.size a.sharp hb
  have hgain : eps d^2 ≤ ∑ j, multiplier x j * gapTest j x := by
    refine le_trans ?_ (single_le_sum (f:=fun j => multiplier x j * gapTest j x)
      (fun j _ => mult_gain x j) (mem_univ k))
    have he : multiplier x k = eps d :=
      min_eq_left (hk.le.trans (le_max_left _ _))
    change eps d^2 ≤ multiplier x k * gapTest k x
    rw [he,sq]
    exact mul_le_mul_of_nonneg_left hk.le (exp_nonneg _)
  have htest (j : Probe d) :
      N n d * (multiplier x j * gapTest j x) ≤
        w*(multiplier x j*births G S w (probe G S j) B) -
        multiplier x j*deaths (probe G S j) B := by
    have h₁ := probe_birth G S B a.r hn a.pos.le a.upper a.hb a.ind hB hSB hb j
    have h₂ := probe_death G S B a.r hn a.degree a.hr a.ind a.hm hSB j w
    have h₃ : gapTest j x ≤
        (w*births G S w (probe G S j) B-deaths (probe G S j) B)/N n d := by
      rw [sub_div,mul_div_right_comm]
      exact sub_le_sub h₁ h₂
    have h₄ := mul_le_mul_of_nonneg_left ((le_div_iff₀ hN).mp h₃) (mult_bounds x j).1
    linarith only [h₄]
  have h₅ := (mul_le_mul_of_nonneg_left hgain hN.le)
  rw [mul_sum] at h₅
  have h₆ := h₅.trans (sum_le_sum (fun j _ => htest j))
  rw [sum_sub_distrib,← mul_sum] at h₆
  have h₇ := weighted_deaths G S B hn a.r a.precise a.degree a.pos.le a.upper
  rw [weighted_births]
  have he : N n d * eps d^2 = 2*(n:ℝ)*gain d := by unfold N gain; field_simp <;> ring
  unfold x at h₆
  linarith only [he,h₆,h₇]

def gamma (d : ℕ) := (gain d/((1+2*d)*bound d))^2/20

theorem gamma_pos (hd : 0 < d) : 0 < gamma d := by
  have hp := bound_pos d
  have hg := gain_pos hd
  unfold gamma
  positivity

theorem EscapeData.energy [NeZero n] (a : EscapeData G S d w s β)
    (f : State G → ℝ) (hf : ∀ X, f X ≠ 0 → ((X.val \ S).card:ℝ) ≤ 0.02*L d*N n d) :
    gamma d * normSq (law G w) f ≤ dirichlet (law G w) (heatBath G w) f := by
  have hM := bound_pos d
  let T := weighted G S w d
  have ht : ∀ U v, |T U v| ≤ bound d :=
    fun U v => weighted_bound G S U a.r a.degree w v
  refine energy_edge G w f (scoreFlow G S w T a.pos.le) a.pos a.upper
    (show 0 < (1+2*d)*bound d by positivity)
    (score_flow_bound G S w T a.pos.le a.upper hM.le ht a.degree) (gain_pos a.r.hd) ?_
  intro X hx
  rw [score_flow_sum G S w T a.pos.le a.ind]
  exact a.drift (X.property.mono fun _ h => (mem_sdiff.mp h).1)
    (disjoint_left.mpr fun _ hi hj => (mem_sdiff.mp hj).2 hi) (hf X hx)

end
end Transition.EscapeMarks
#print axioms Transition.EscapeMarks.EscapeData.energy
