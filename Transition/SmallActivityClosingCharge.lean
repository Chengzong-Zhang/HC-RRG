import Transition.SmallActivityClosingShell
import Transition.SmallActivityLemma171
namespace Transition.Closing
open P8Hardcore Finset Real Local Part Smooth Relative
noncomputable section
open Classical
set_option maxHeartbeats 1100000
variable {n d : ℕ} (G : Graph n) (u : Fin n → ℝ) (g : Field G) 

variable (f t : State G → ℝ) {α C ε P : ℝ} {k s L T N : ℕ}

def SmoothAt (ε P : ℝ) (L : ℕ) :=
  ∀ B, pseudo G B → ∀ h, birthEnergy G u (root G u B h) ≤
    D G u Bᶜ h + ε*D G u B h + P*D G u (Smooth.rim G B L) h

theorem coord_mass (hu : ∀ i, 0 < u i) :
    ∑ i, mean (hardCore G u) (fun X => weightedField G u g i X ^ 2) = E G u g := by
  refine sum_congr rfl fun i _ => ?_
  rw [Amp.mean_idx]
  simp only [mean,weightedField,mul_pow,sq_sqrt (hu i).le]

theorem potential_charge (hu : ∀ i, 0 < u i) (hf : ∀ X, 0 < f X) (ht : Equation G u f t)
    (hd : DegreeLE G d) (hs : Amp.Balls G s) (hst : s ≤ T)
    (hα : 0 ≤ α) (hc : 0 ≤ C)
    (he : ∀ X i (hi : Available G X i), |t (insertState G X i hi) - t X| ≤ 2*C*α)
    (hm : SmoothAt G u ε P L) :
    potential G u t g ≤ remoteD G u g s + ε*localD G u g s + P*layerD G u g s L +
      4*C*α*((d:ℝ)+1)^T*E G u g := by
  rw [← potential_sum G u t g hu,← coord_mass G u g hu,remoteD,localD,layerD,
    mul_sum,mul_sum,mul_sum,← sum_add_distrib,← sum_add_distrib,← sum_add_distrib]
  refine sum_le_sum fun i _ => ?_
  let B := ball G s i
  let h := weightedField G u g i
  have h1 := RandomMark.root_potential G u t hu (by positivity : 0 ≤ 2*C*α) he B h
  have h2 := picone_lower G u f t hu hf ht (root G u B h)
  have h3 := hm B (Green.pseudo_of_single _ (hs i)) h
  have hB : (B.card:ℝ) ≤ ((d:ℝ)+1)^T := by
    have h := (Spread.ball_card G hd i s).trans
      (Nat.pow_le_pow_right (show 0 < d+1 by omega) hst)
    exact_mod_cast h
  have hcost : 2*(B.card:ℝ)*(2*C*α) ≤ 4*C*α*((d:ℝ)+1)^T := by
    linarith only [mul_le_mul_of_nonneg_left hB (by positivity : 0 ≤ 4*C*α)]
  exact h1.trans (add_le_add (h2.trans h3) (mul_le_mul_of_nonneg_right hcost
    (sum_nonneg fun X _ => mul_nonneg (hardCore_pos G u hu X).le (sq_nonneg _))))

theorem cutoff_charge (hu : ∀ i, 0 < u i) (hf : ∀ X, 0 < f X) (ht : Equation G u f t)
    (hd : DegreeLE G d) (hs : Amp.Balls G s) (hst : s ≤ T) (hk : 1 ≤ k) (hks : k ≤ s)
    (hα : 0 ≤ α) (hc : 1 ≤ C) (hr : RatioUpper G f C)
    (hl : ∀ X, t X = α*log (f X ^ 2))
    (he : ∀ X i (hi : Available G X i), |t (insertState G X i hi) - t X| ≤ 2*C*α)
    (hm : SmoothAt G u ε P L) (hε : 0 ≤ ε) :
    let g := birthGradient G f
    Trunc.Kt G u g k ≤ ε*localD G u g T + P*layerD G u g s L +
      (4*C*((d:ℝ)+1)^T+2*C)*α*birthEnergy G u f := by
  intro g
  have h1 := potential_charge G u g f t hu hf ht hd hs hst hα (zero_le_one.trans hc) he hm
  have h2 := remote_mono G u g hu hks
  rw [remote_eq G u g k hk hu] at h2
  have h3 := mul_le_mul_of_nonneg_left (local_mono G u g hu hst) hε
  have h4 := mul_le_mul_of_nonneg_left (remainder_bounds G u f hu hf hc hr).2 hα
  have h5 : K G u g = potential G u t g + 2*α*remainder G u f :=
    cancellation G u f t hu hf ht hl
  have h6 : E G u g = birthEnergy G u f := E_gradient G u f
  rw [h6] at h1
  rw [Trunc.Kt_eq G u g k hk]
  linarith only [h1,h2,h3,h4,h5]

theorem smaller_balls (h : Amp.Balls G T) (hs : s ≤ T) : Amp.Balls G s := by
  intro i
  let e : ↥(ball G s i) → ↥(ball G T i) := fun j => ⟨j.val,ball_sub G hs i j.property⟩
  exact cycle_comap _ e (fun _ _ he => Subtype.ext (congrArg (fun j : ↥(ball G T i) => j.val) he)) (h i)
end
end Transition.Closing
#print axioms Transition.Closing.cutoff_charge
namespace Transition.Closing
open P8Hardcore Finset Real Local Part Smooth Relative
noncomputable section
open Classical
set_option maxHeartbeats 1100000
variable {n d : ℕ} (G : Graph n) (u : Fin n → ℝ) (g : Field G) 

variable (f t : State G → ℝ) {α C D₁ ε P δ : ℝ} {k L T N : ℕ}

def chargeBound (d : ℕ) (D₁ : ℝ) := D₁ + 1.05*((d:ℝ)+1)
def loss (d T : ℕ) (C : ℝ) := 4*C*((d:ℝ)+1)^T+2*C

theorem finite_cutoff (hu : ∀ i, 0 < u i) (hu' : ∀ i, u i ≤ 1.05)
    (hf : ∀ X, 0 < f X) (ht : Equation G u f t) (hd : DegreeLE G d)
    (hg : Amp.Balls G (k+N*(2*(L+2)))) (hk : 1 ≤ k)
    (hα : 0 ≤ α) (hc : 1 ≤ C) (hr : RatioUpper G f C)
    (hl : ∀ X, t X = α*log (f X ^ 2))
    (he : ∀ X i (hi : Available G X i), |t (insertState G X i hi) - t X| ≤ 2*C*α)
    (hm : SmoothAt G u ε P L) (hε : 0 ≤ ε) (hP : 0 ≤ P)
    (hA : 0 < birthEnergy G u f)
    (hD : Trunc.Ht G u (birthGradient G f) (k+N*(2*(L+2))) ≤ D₁*birthEnergy G u f)
    (hN : chargeBound d D₁ < (N:ℝ)*δ) :
    Trunc.Kt G u (birthGradient G f) k / birthEnergy G u f ≤
      ε*chargeBound d D₁ + P*δ + loss d (k+N*(2*(L+2))) C*α := by
  let g := birthGradient G f
  let T := k+N*(2*(L+2))
  let a := birthEnergy G u f
  have hg' : Legal G g := fun _ _ h => dif_neg h
  have h1 : localD G u g T ≤ chargeBound d D₁*a := by
    have h := local_charge G u g T hd hu hu' hg'
    have h2 : E G u g = a := E_gradient G u f
    rw [h2] at h
    unfold chargeBound
    rw [add_mul]
    exact h.trans (add_le_add hD le_rfl)
  have h2 : localD G u g T < (N:ℝ)*(δ*a) :=
    h1.trans_lt ((mul_lt_mul_of_pos_right hN hA).trans_eq (mul_assoc _ _ _))
  obtain ⟨s,hks,hst,h3⟩ := thin_layer G u g hu k L N h2
  have h4 := cutoff_charge G u f t hu hf ht hd (smaller_balls G hg hst) hst hk hks
    hα hc hr hl he hm hε
  rw [div_le_iff₀ hA]
  refine h4.trans ((add_le_add (add_le_add (mul_le_mul_of_nonneg_left h1 hε)
    (mul_le_mul_of_nonneg_left h3 hP)) le_rfl).trans_eq ?_)
  unfold loss a
  ring

theorem uniform_smoothing (hd : 3 ≤ d) (hε : 0 < ε) :
    ∃ (L : ℕ) (P : ℝ), 0 < P ∧ ∀ (m : ℕ) (H : Graph m) (z α : ℝ)
    (g t : State H → ℝ), Euler H g t d z α → SmoothAt H (fun _ => z) ε P L := by
  have h0 : 3 ≤ (d:ℝ) := by exact_mod_cast hd
  have h : 0 < (d:ℝ) := by linarith
  obtain ⟨L,P,hP,hsm⟩ := lemma161_proved d hd (1/(2*d)) (by positivity)
    ((div_le_iff₀ (by positivity)).mpr (by linarith)) ε hε
  refine ⟨L,P,hP,?_⟩
  intro m H z α g t he B hb f
  rw [root_eq]
  exact hsm m H _ he.1 (fun _ => ⟨he.2.1,he.2.2.1⟩) B hb f
end
end Transition.Closing
#print axioms Transition.Closing.finite_cutoff