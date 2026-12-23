import Transition.SmallActivityBridgeCompact
import Mathlib.Topology.Sequences
namespace Transition.Bridge
open P8Hardcore Finset Real Local Filter Topology
noncomputable section
open Classical
set_option maxHeartbeats 1200000
variable {d : ℕ} {n : ℕ → ℕ} {G : ∀ i, Graph (n i)} {v : ℕ → ℝ}
  {g : ∀ i, Field (G i)} {R : ∀ i, State (G i) → ℝ} {T : ℕ → Option ℕ}
open Spread

theorem joint (x : ℕ → ℕ → ℝ) {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ k, ∀ᶠ i in atTop, |x i k| ≤ C) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ y : ℕ → ℝ,
      ∀ k, Tendsto (fun i => x (φ i) k) atTop (𝓝 (y k)) := by
  let p (i k : ℕ) := if |x i k| ≤ C then x i k else 0
  let K := {y : ℕ → ℝ | ∀ k, y k ∈ Set.Icc (-C) C}
  have hc : IsCompact K := isCompact_pi_infinite (s:=fun _ : ℕ => Set.Icc (-C) C)
    (fun _ => isCompact_Icc)
  have hp (i) : p i ∈ K := by
    intro k
    apply abs_le.mp
    unfold p
    split
    · assumption
    simpa using hC
  obtain ⟨w,_,φ,hφ,hl⟩ := hc.tendsto_subseq hp
  refine ⟨φ,hφ,w,fun k => ((tendsto_pi_nhds.mp hl) k).congr' ?_⟩
  filter_upwards [hφ.tendsto_atTop.eventually (h k)] with i hi
  exact if_pos hi

def stat (G : Graph d) (v : ℝ) (g : Field G) (R : State G → ℝ) (T : Option ℕ) : ℕ → ℝ
  | 0 => v
  | 1 => E G (fun _ => v) g
  | 2 => adjacencyTransfer G (fun _ => v) g R
  | 3 => kinetic G (fun _ => v) g T
  | k+4 => energyTransfer G (fun _ => v) g R k

section
variable {m : ℕ} (H : Graph m) (w : ℝ) (h : Field H) (r : State H → ℝ)
    {M : ℝ} (S : Option ℕ)

theorem transfer_nn (hw : 0 < w) (k : ℕ) : 0 ≤ energyTransfer H (fun _ => w) h r k := by
  have hp (X) := hardCore_pos H (fun _ => w) (fun _ => hw) X
  unfold energyTransfer mean tilted
  refine sum_nonneg fun X _ => mul_nonneg (mul_nonneg (sq_nonneg _) (hp X).le)
    (div_nonneg (sum_nonneg (fun i _ => sum_nonneg (fun j _ => ?_))) (Nat.cast_nonneg _))
  unfold rootedDiff
  split_ifs <;> positivity

theorem trunc_decomp (hw : 0 < w) (hf : Diffuse H (fun _ => w) h r M) (hn : 0 < m) :
    Angle.trunc H (fun _ => w) h S = (1+w)*E H (fun _ => w) h +
      adjacencyTransfer H (fun _ => w) h r + kinetic H (fun _ => w) h S := by
  rw [homogeneous,adjacencyTransfer,root_adj H _ h r (fun _ => hw) hf hn]
  rfl

theorem bad_bounds (hn : 0 < m) (hd : DegreeLE H d) (hw : 0 < w) (hw' : w ≤ 1.05)
    (hf : Diffuse H (fun _ => w) h r M) (hE : E H (fun _ => w) h ≤ 1)
    (hbad : Angle.trunc H (fun _ => w) h S ≤ E H (fun _ => w) h / 4) :
    |adjacencyTransfer H (fun _ => w) h r| ≤ 4+2*d ∧
    0 ≤ kinetic H (fun _ => w) h S ∧ kinetic H (fun _ => w) h S ≤ 1+2*d := by
  let u := fun _ : Fin m => w
  have hu (i) : 0 < u i := hw
  have he := Amp.E_nonnegative H u h hu
  have hf' := Amp.lower_bound H u h hd hu (fun _ => hw')
  have h0 := trunc_decomp H w h r none hw hf hn
  rw [Angle.trunc,kinetic] at h0
  have h1 := trunc_decomp H w h r S hw hf hn
  have h2 : 0 ≤ kinetic H u h S := by
    cases S with
    | none => exact H_nonneg H u h hu
    | some s => exact Trunc.Ht_nn H u h s hu
  have h3 := mul_le_mul_of_nonneg_left hE (by positivity : 0 ≤ 1.05*(d:ℝ))
  have h4 := mul_le_mul_of_nonneg_right hw' he
  have h5 := Nat.cast_nonneg (α:=ℝ) d
  unfold u at he hf' h2 h4
  refine ⟨abs_le.mpr ⟨?_,?_⟩,h2,?_⟩
  · linarith only [h0,hf',h3,h4,h5,hE]
  · linarith only [hbad,h1,h2,he,h5,mul_nonneg hw.le he]
  linarith only [h0,hf',h1,h3,h5,hbad,he]

theorem transfer_le (hn : 0 < m) (hd : DegreeLE H d) (hw : 0 < w)
    (hf : Diffuse H (fun _ => w) h r M) (hM : 0 ≤ M)
    {k : ℕ} (hk : ∀ t, S = some t → k ≤ t) {ε : ℝ} (he : 0 < ε) :
    energyTransfer H (fun _ => w) h r k ≤
      (1+ε)*kinetic H (fun _ => w) h S +
        ((1+1/ε)*((d:ℝ)+1)^k*M)*(birthEnergy H (fun _ => w) r / m) := by
  have hh := local_lower H h r hw hM he hf hd hk hn
  rw [trunc_decomp H w h r S hw hf hn] at hh
  have h' := le_of_add_le_add_left hh
  rw [div_le_iff₀ (by positivity)] at h'
  linarith only [h']
end
end
end Transition.Bridge
#print axioms Transition.Bridge.joint
#print axioms Transition.Bridge.bad_bounds
#print axioms Transition.Bridge.transfer_le