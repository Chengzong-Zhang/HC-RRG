import Transition.SmallActivityClosingDiagonal
namespace Transition
open P8Hardcore Finset Real Local Filter Topology
noncomputable section
open Classical
set_option maxHeartbeats 1200000

namespace Native18
variable {n : ℕ} (G : Graph n) (z : ℝ) (f : State G → ℝ)
def g (i : Fin n) (X : State G) := 1/√(Native151.D G z f) * Native171.grad G f i X

def radius (X : State G) := √(∑ i, z*(g G z f i X)^2)
def direction (X : State G) (i : Fin n) := √z * g G z f i X / radius G z f X
def angular := ∑ X, Native91.law G (fun _ => z) X *
  ∑ j, if hj : Available G X j then
    let Y := insertState G X j hj
    z*radius G z f X*radius G z f Y*∑ i, (direction G z f X i-direction G z f Y i)^2
  else 0

def ordered (h : Fin n → State G → ℝ) (k : ℕ) :=
  ∑ i, ∑ j, ∑ X, Native91.law G (fun _ => z) X *
    if ∃ p : G.Walk i j, p.length ≤ k then Native91.entry G (fun _ => z) h X i j else 0

def coeff (k : ℕ) := ordered G z (Native171.grad G f) k / Native151.D G z f

theorem order_eq (h : Field G) (hh : Legal G h) (k : ℕ) :
    ordered G z h k = Trunc.Kt G (fun _ => z) h k := by
  have he : Native91.clip G h = h := by
    funext i X
    by_cases ha : Available G X i
    · exact if_pos ha
    exact (if_neg ha).trans (hh i X ha).symm
  unfold ordered Trunc.Kt fieldSum
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  change _ = @mean _ (Small.stateFintype G) (hardCore G (fun _ => z)) (fun X => Trunc.kAt G (fun _ => z) h k X i j)
  rw [← Amp.mean_idx]
  unfold mean
  refine sum_congr rfl fun X _ => ?_
  dsimp only
  rw [Native91.entry_eq,he]
  by_cases hx : Part.Close G k i j
  · rw [if_pos (show ∃ p : G.Walk i j, p.length ≤ k from hx),Trunc.kAt,if_pos hx];rfl
  rw [if_neg (show ¬ ∃ p : G.Walk i j, p.length ≤ k from hx),Trunc.kAt,if_neg hx];rfl

theorem coeff_eq (k : ℕ) : coeff G z f k = Closing.ratioK G z f k := by
  rw [coeff,order_eq G z _ (show Legal G (Native171.grad G f) from fun _ _ h => dif_neg h)]
  rfl

theorem field_eq (k : ℕ) (hk : 1 ≤ k) :
    ordered G z (g G z f) k = Closing.truncF G z (Closing.rawField G z f) k := by
  have hl : Legal G (g G z f) := fun i X h => by simp [g,Native171.grad,h]
  rw [order_eq G z _ hl,Trunc.Kt_eq _ _ _ _ hk]
  rfl

theorem angular_eq : angular G z f =
    Angle.I G (fun _ => z) (Closing.rawField G z f) := by
  rw [Angle.I_eq]
  rfl
end Native18

def TruncatedClosing : Prop :=
  ∀ d : ℕ, 3 ≤ d →
    ∀ (n : ℕ → ℕ) (G : ∀ k, Graph (n k)) (z α : ℕ → ℝ)
      (f t : ∀ k, State (G k) → ℝ), Tendsto n atTop atTop →
      Tendsto α atTop (𝓝 0) → RandomMark.Hosts n G →
      (∀ᶠ k in atTop, Relative.Euler (G k) (f k) (t k) d (z k) (α k)) →
        let g := fun i => Closing.rawField (G i) (z i) (f i)
        (∀ k, 2 ≤ k → limsup (fun i => Closing.ratioK (G i) (z i) (f i) k) atTop ≤ 0) ∧
        Closing.UnitAngular n G z g ∧
        ∃ k : ℕ → ℕ, (∀ i, 2 ≤ k i) ∧ Tendsto k atTop atTop ∧
          (∀ᶠ i in atTop, Closing.truncF (G i) (z i) (g i) (k i) ≤ (k i:ℝ)⁻¹) ∧
          limsup (fun i => Closing.truncF (G i) (z i) (g i) (k i)) atTop ≤ 0 ∧
          liminf (fun i => Closing.truncF (G i) (z i) (g i) (k i)) atTop ≤ 0

theorem truncatedClosing_proved : TruncatedClosing := by
  intro d hd n G z α f t hn ha hh he
  exact ⟨fun _ hk => Closing.ls_truncated hd hn ha hh he (by omega),
    Closing.diagonal hd hn ha hh he⟩

def TruncatedClosingSemantic : Prop :=
  ∀ d : ℕ, 3 ≤ d →
    ∀ (n : ℕ → ℕ) (G : ∀ k, Graph (n k)) (z α : ℕ → ℝ)
      (f t : ∀ k, State (G k) → ℝ), Tendsto n atTop atTop →
      Tendsto α atTop (𝓝 0) → Native171.graphs n G →
      (∀ᶠ k in atTop, Native151.data (G k) (z k) (f k) d (α k) (t k)) →
        let g := fun i => Native18.g (G i) (z i) (f i)
        let R := fun i => Native18.radius (G i) (z i) (f i)
        (∀ k, 2 ≤ k → limsup (fun i => Native18.coeff (G i) (z i) (f i) k) atTop ≤ 0) ∧
        (∃ C : ℝ, 0 < C ∧ ∀ᶠ i in atTop,
          (∀ j X, ¬Available (G i) X j → g i j X = 0) ∧
          (∑ X, Native91.law (G i) (fun _ => z i) X * (R i X)^2) = 1 ∧
          0 ≤ Native18.angular (G i) (z i) (f i) ∧ Native18.angular (G i) (z i) (f i) ≤ C) ∧
        Tendsto (fun i => Native151.D (G i) (z i) (R i) / (n i:ℝ)) atTop (𝓝 0) ∧
        ∃ k : ℕ → ℕ, (∀ i, 2 ≤ k i) ∧ Tendsto k atTop atTop ∧
          (∀ᶠ i in atTop, Native18.ordered (G i) (z i) (g i) (k i) ≤ (k i:ℝ)⁻¹) ∧
          limsup (fun i => Native18.ordered (G i) (z i) (g i) (k i)) atTop ≤ 0 ∧
          liminf (fun i => Native18.ordered (G i) (z i) (g i) (k i)) atTop ≤ 0

theorem truncatedClosing_semantic_of (root : TruncatedClosing) : TruncatedClosingSemantic := by
  intro d hd n G z α f t hn ha hh he g R
  obtain ⟨h1,⟨⟨C,hC,hg⟩,hR⟩,k,hk,ht,hg'⟩ := root d hd n G z α f t hn ha
    (Native171.host hh) (he.mono fun _ hi => Native151.euler _ _ _ hd hi)
  refine ⟨?_,⟨C,hC,?_⟩,hR,k,hk,ht,?_⟩
  · simp only [Native18.coeff_eq];exact h1
  · filter_upwards [hg] with i hi
    rw [Native18.angular_eq]
    exact ⟨hi.1,hi.2.2.1,hi.2.2.2⟩
  have he' (i) : Native18.ordered (G i) (z i) (g i) (k i) =
      Closing.truncF (G i) (z i) (Closing.rawField (G i) (z i) (f i)) (k i) :=
    Native18.field_eq _ _ _ _ (le_trans (by decide : 1 ≤ 2) (hk i))
  simp only [he']
  exact hg'

theorem truncatedClosing_semantic_proved : TruncatedClosingSemantic :=
  truncatedClosing_semantic_of truncatedClosing_proved
end
end Transition
#print axioms Transition.truncatedClosing_proved
#print axioms Transition.truncatedClosing_semantic_proved