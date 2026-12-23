import Transition.SmallActivityRooted
namespace Transition.Spread
open P8Hardcore Finset Real Part Amp Local
noncomputable section
open Classical
set_option maxHeartbeats 800000
variable {n : ℕ} (G : Graph n) (u : Fin n → ℝ) (g : Field G) (R : State G → ℝ)

def diag (X : State G) (i j : Fin n) :=
  if i = j then (1 + u i) * mass G u g X i else 0
def adj (X : State G) (i j : Fin n) :=
  if G.Adj i j then adjProd G u g X i j else 0

theorem decomposition :
    K G u g = fieldSum G u (diag G u g) + H G u g + fieldSum G u (adj G u g) := by
  simp only [K,H,mean,fieldSum,← sum_add_distrib]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => sum_congr rfl fun X _ => ?_
  by_cases he : i = j
  · subst j
    simp [diag,adj,polar,diffTerm,mass,sq,mul_assoc]
  by_cases ha : G.Adj i j <;> simp [diag,adj,adjProd,polar,diffTerm,he,ha,sq]

theorem diag_const (a : ℝ) :
    fieldSum G (fun _ => a) (diag G (fun _ => a) g) = (1+a) * E G (fun _ => a) g := by
  rw [state_sum,state_E,mean,mean,mul_sum]
  refine sum_congr rfl fun X _ => ?_
  simp [diag,Q,mul_sum,mul_left_comm]

theorem Ht_upper (hu : ∀ i, 0 < u i) (k : ℕ) : Trunc.Ht G u g k ≤ H G u g := by
  unfold Trunc.Ht H fieldSum mean
  refine sum_le_sum fun i _ => sum_le_sum fun j _ => sum_le_sum fun X _ => ?_
  refine mul_le_mul_of_nonneg_left ?_ (hardCore_pos G u hu X).le
  dsimp only [Trunc.hAt]
  split
  · exact le_rfl
  exact diff_nonneg G u g hu i j X

def kinetic (T : Option ℕ) := match T with
  | none => H G u g
  | some k => Trunc.Ht G u g k

theorem homogeneous (a : ℝ) (T : Option ℕ) :
    Angle.trunc G (fun _ => a) g T =
      (1+a)*E G (fun _ => a) g + fieldSum G (fun _ => a) (adj G (fun _ => a) g) +
        kinetic G (fun _ => a) g T := by
  cases T <;> simp only [kinetic,Angle.trunc,decomposition,diag_const] <;> ring

def adjacencyTransfer :=
  mean (tilted G u R) (fun X => (∑ i, ∑ j, rootedAdj G u g R X i j)/n)
def energyTransfer (k : ℕ) :=
  mean (tilted G u R) (fun X => (∑ i, ∑ j, rootedDiff G u g R k X i j)/n)

theorem local_lower {a M ε : ℝ} (ha : 0 < a) (hM : 0 ≤ M) (he : 0 < ε)
    (hf : Diffuse G (fun _ => a) g R M) {d : ℕ} (hd : DegreeLE G d)
    {k : ℕ} {T : Option ℕ} (hk : ∀ t, T = some t → k ≤ t) (hn : 0 < n) :
    (1+a)*E G (fun _ => a) g + adjacencyTransfer G (fun _ => a) g R +
      (energyTransfer G (fun _ => a) g R k -
        ((1+1/ε)*((d:ℝ)+1)^k*M) * (birthEnergy G (fun _ => a) R / n))/(1+ε) ≤
      Angle.trunc G (fun _ => a) g T := by
  have hu : ∀ _i : Fin n, 0 < a := fun _ => ha
  rw [homogeneous,adjacencyTransfer,root_adj G _ g R hu hf hn]
  refine add_le_add le_rfl ?_
  rw [div_le_iff₀ (by positivity),sub_le_iff_le_add,mul_comm _ (1+ε)]
  refine (root_transfer G _ g R hu hM he hf hd (le_refl k) hn).trans
    (add_le_add (mul_le_mul_of_nonneg_left ?_ (by positivity)) le_rfl)
  cases T with
  | none => exact Ht_upper G _ g hu k
  | some t => exact Ht_mono G _ g hu (hk t rfl)
end
end Transition.Spread
#print axioms Transition.Spread.local_lower
