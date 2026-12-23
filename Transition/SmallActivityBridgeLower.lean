import Transition.SmallActivityBridgeJoint
namespace Transition.Bridge
open P8Hardcore Finset Real Local Filter Topology
noncomputable section
open Classical
set_option maxHeartbeats 1200000
variable {d : ℕ} {n : ℕ → ℕ} {G : ∀ i, Graph (n i)} {v : ℕ → ℝ}
  {g : ∀ i, Field (G i)} {R : ∀ i, State (G i) → ℝ} {T : ℕ → Option ℕ}
open Spread
variable {a M : ℝ}

def Normal (n : ℕ → ℕ) (G : ∀ i, Graph (n i)) (v : ℕ → ℝ)
    (R : ∀ i, State (G i) → ℝ) (g : ∀ i, Field (G i)) (M : ℝ) :=
  let u := RandomMark.uniform n v
  ∀ᶠ i in atTop, Legal (G i) (g i) ∧ E (G i) (u i) (g i) ≤ 1 ∧
    Diffuse (G i) (u i) (g i) (R i) M

def sample (n : ℕ → ℕ) (G : ∀ i, Graph (n i)) (v : ℕ → ℝ)
    (R : ∀ i, State (G i) → ℝ) (g : ∀ i, Field (G i)) (T : ℕ → Option ℕ) (i k : ℕ) :=
  stat (G i) (v i) (g i) (R i) (T i) k

theorem bounded (hd : 3 ≤ d) (ha : 0 < a)
    (hn : Tendsto n atTop atTop) (hv : ∀ᶠ i in atTop, DegreeLE (G i) d ∧ a ≤ v i ∧ v i ≤ 1.05)
    (ht : IncreasingCut T) (hr : Envelope n G v R) (hM : 0 ≤ M)
    (hg : Normal n G v R g M)
    (hbad : ∀ᶠ i in atTop, Angle.trunc (G i) (RandomMark.uniform n v i) (g i) (T i) ≤
      E (G i) (RandomMark.uniform n v i) (g i)/4) :
    ∀ k, ∀ᶠ i in atTop, |sample n G v R g T i k| ≤ 8+4*(d:ℝ) := by
  intro k
  let u := RandomMark.uniform n v
  let B := (1+1/(1:ℝ))*((d:ℝ)+1)^(k-4)*M
  have hd' : 3 ≤ (d:ℝ) := by exact_mod_cast hd
  have hb : Tendsto (fun i => B*(birthEnergy (G i) (u i) (R i)/n i)) atTop (𝓝 0) := by
    simpa only [mul_zero] using hr.2.const_mul B
  filter_upwards [hv,hg,hbad,hn.eventually (eventually_gt_atTop 0),ht (k-4),
    hb.eventually (ge_mem_nhds zero_lt_one)] with i hi hg' hbad' hn' ht' hb'
  have hp := ha.trans_le hi.2.1
  have hEn := Amp.E_nonnegative (G i) (fun _ => v i) (g i) (fun _ => hp)
  have hE : E (G i) (fun _ => v i) (g i) ≤ 1 := hg'.2.1
  obtain ⟨ha',hk,hk'⟩ := bad_bounds (G i) (v i) (g i) (R i) (T i) hn' hi.1 hp hi.2.2
    hg'.2.2 hE hbad'
  have he := transfer_le (G i) (v i) (g i) (R i) (T i) hn' hi.1 hp hg'.2.2 hM ht' zero_lt_one
  have h1 := transfer_nn (G i) (v i) (g i) (R i) hp (k-4)
  have h2 : energyTransfer (G i) (fun _ => v i) (g i) (R i) (k-4) ≤ 8+4*d := by
    unfold B u RandomMark.uniform at hb'
    linarith only [he,hb',hk']
  unfold sample
  match k with
  | 0 => rw [stat,abs_of_pos hp];linarith only [hi.2.2,hd']
  | 1 => rw [stat,abs_of_nonneg hEn];linarith only [hE,hd']
  | 2 => rw [stat];linarith only [ha',hd']
  | 3 => rw [stat,abs_of_nonneg hk];linarith only [hk',hd']
  | k+4 =>
    rw [stat,abs_of_nonneg (transfer_nn _ _ _ _ hp k)]
    exact h2

def Convergent (n : ℕ → ℕ) (G : ∀ i, Graph (n i)) (v : ℕ → ℝ)
    (R : ∀ i, State (G i) → ℝ) (g : ∀ i, Field (G i)) (T : ℕ → Option ℕ)
    (φ : ℕ → ℕ) (y : ℕ → ℝ) :=
  ∀ k, Tendsto (fun i => sample n G v R g T (φ i) k) atTop (𝓝 (y k))

variable {φ : ℕ → ℕ} {y : ℕ → ℝ}

theorem second_le (ha : 0 < a) (hn : Tendsto n atTop atTop)
    (hv : ∀ᶠ i in atTop, DegreeLE (G i) d ∧ a ≤ v i ∧ v i ≤ 1.05)
    (ht : IncreasingCut T) (hr : Envelope n G v R) (hM : 0 ≤ M)
    (hg : Normal n G v R g M) (hφ : Tendsto φ atTop atTop)
    (hy : Convergent n G v R g T φ y) (k : ℕ) :
    0 ≤ y (k+4) ∧ y (k+4) ≤ y 3 := by
  let u := RandomMark.uniform n v
  constructor
  · refine ge_of_tendsto (hy (k+4)) ?_
    filter_upwards [hφ.eventually hv] with i hi
    exact transfer_nn (G (φ i)) (v (φ i)) (g (φ i)) (R (φ i)) (ha.trans_le hi.2.1) k
  have h (ε : ℝ) (he : 0 < ε) : y (k+4) ≤ (1+ε)*y 3 := by
    let B := (1+1/ε)*((d:ℝ)+1)^k*M
    have hh := ((hy 3).const_mul (1+ε)).add ((hr.2.comp hφ).const_mul B)
    rw [mul_zero,add_zero] at hh
    refine le_of_tendsto_of_tendsto (hy (k+4)) hh ?_
    filter_upwards [hφ.eventually hv,hφ.eventually hg,hφ.eventually (ht k),
      (hn.comp hφ).eventually (eventually_gt_atTop 0)] with i hi hg' ht' hn'
    exact transfer_le _ _ _ _ _ hn' hi.1 (ha.trans_le hi.2.1) hg'.2.2 hM ht' he
  have hh : Tendsto (fun ε : ℝ => (1+ε)*y 3) (𝓝[>] 0) (𝓝 (y 3)) := by
    have h0 : Tendsto (fun ε : ℝ => ε) (𝓝[>] 0) (𝓝 0) := tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
    simpa using (h0.const_add 1).mul_const (y 3)
  exact ge_of_tendsto hh (eventually_mem_nhdsWithin.mono fun ε he => h ε he)
end
end Transition.Bridge
#print axioms Transition.Bridge.bounded
#print axioms Transition.Bridge.second_le