import Transition.SmallActivityBridgeMarked
import Transition.SmallActivityBridgeToggle
namespace Transition.Table
noncomputable section
open Classical P8Hardcore Finset Filter
open scoped Topology
set_option maxHeartbeats 1000000
variable {V : Type} {B : ℝ}
open Spread Local Band Empirical MeasureTheory
variable {m d : ℕ} {G : Graph m} {W : Type} [Fintype W] {N : V → Fin d → V}
  {p : W → ℝ} {π : W → V → Fin m} {o : V} {w : ℝ} {g : Field G} {R : State G → ℝ}

def Uniform (p : W → ℝ) (π : W → V → Fin m) (o : V) :=
  ∀ f : Fin m → ℝ, mean p (fun a => f (π a o)) = (∑ i, f i) / m

def weights (G : Graph m) (w : ℝ) (R : State G → ℝ) (p : W → ℝ) (s : State G × W) :=
  tilted G (fun _ => w) R s.1 * p s.2

def draw (G : Graph m) (g : Field G) (R : State G → ℝ) (π : W → V → Fin m) (s : State G × W) :=
  record G g R (π s.2) s.1

theorem average_weights (G : Graph m) (w : ℝ) (R : State G → ℝ) (p : W → ℝ)
    (f : State G × W → ℝ) :
    mean (weights G w R p) f =
      mean (tilted G (fun _ => w) R) (fun X => mean p (fun a => f (X,a))) := by
  simp only [mean,Fintype.sum_prod_type,weights,mul_assoc,mul_sum]

theorem tilt_probability (hw : 0 < w)
    (hR : normSq (hardCore G (fun _ => w)) R = 1) :
    IsProbability (tilted G (fun _ => w) R) := by
  refine ⟨fun X => mul_nonneg (sq_nonneg _) (hardCore_pos _ _ (fun _ => hw) _).le,?_⟩
  exact (sum_congr rfl fun X _ => mul_comm _ _).trans hR

theorem weights_probability (hw : 0 < w) (hp : IsProbability p)
    (hR : normSq (hardCore G (fun _ => w)) R = 1) :
    IsProbability (weights G w R p) := by
  have ht := tilt_probability hw hR
  refine ⟨fun x => mul_nonneg (ht.1 _) (hp.1 _),?_⟩
  rw [Fintype.sum_prod_type]
  simp only [weights,← mul_sum,hp.2,mul_one,ht.2]

theorem average_projected (G : Graph m) (w : ℝ) (R : State G → ℝ)
    (hu : Uniform p π o) (f : State G → Fin m → ℝ) :
    mean (weights G w R p) (fun s => f s.1 (π s.2 o)) =
      mean (tilted G (fun _ => w) R) (fun X => (∑ i, f X i) / m) := by
  rw [average_weights]
  exact congrArg _ (funext fun X => hu (f X))

def square (o : V) (x : Record V) := x.2 o [] ^ 2
def adjacent (N : V → Fin d → V) (o : V) (x : Record V) :=
  ∑ j, x.2 o [] * x.2 (N o j) []

theorem mean_square (hu : Uniform p π o) {M : ℝ} (hf : Diffuse G (fun _ => w) g R M)
    (hw : 0 < w) (hm : 0 < m) :
    w * mean (weights G w R p) (fun s => square o (draw G g R π s)) =
      E G (fun _ => w) g := by
  rw [← root_energy G _ _ _ (fun _ => hw) hf hm,
    ← average_projected G w R hu (fun X i => w * Spread.z G g R i X ^ 2)]
  unfold mean
  rw [mul_sum]
  exact sum_congr rfl fun _ _ => mul_left_comm _ _ _

theorem mean_adjacent (hu : Uniform p π o) (hπ : ∀ a, Covers N G (π a)) :
    w^2 * mean (weights G w R p) (fun s => adjacent N o (draw G g R π s)) =
      adjacencyTransfer G (fun _ => w) g R := by
  rw [adjacencyTransfer,← average_projected G w R hu
    (fun X i => ∑ j, rootedAdj G (fun _ => w) g R X i j)]
  unfold mean
  rw [mul_sum]
  refine sum_congr rfl fun s _ => ?_
  rw [mul_left_comm]
  apply congrArg (weights G w R p s * ·)
  dsimp only
  let f (j : Fin m) := w*w*(Spread.z G g R (π s.2 o) s.1 * Spread.z G g R j s.1)
  have hh := (hπ s.2).sum o f
  simp only [rateAdj,adjacencyEntry,ite_mul,one_mul,zero_mul] at hh
  rw [adjacent,mul_sum,sq]
  exact hh
end
end Transition.Table
#print axioms Transition.Table.mean_square
#print axioms Transition.Table.mean_adjacent