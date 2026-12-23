import Transition.SmallActivityGreen
namespace Transition.Green
open P8Hardcore Finset Real Local
noncomputable section
open Classical
set_option maxHeartbeats 850000
variable {V : Type} [Fintype V] (G : SimpleGraph V) (u σ : V → ℝ)

def plus (g : Field G) : Field G := fun i X => max (g i X) 0

omit [Fintype V] in
theorem row_plus (hu : ∀ i, 0 < u i) (g : Field G)
    (i j : V) (X : State G) (hi : 0 ≤ g i X) :
    row G u (plus G g) i j X ≤ row G u g i j X := by
  have he : plus G g i X = g i X := max_eq_left hi
  have hn (k Y) : g k Y ≤ plus G g k Y := le_max_left _ _
  unfold row
  by_cases hij : i = j
  · rw [if_pos hij,if_pos hij,he]
  rw [if_neg hij,if_neg hij]
  by_cases ha : G.Adj i j
  · rw [if_pos ha,if_pos ha]
    exact neg_le_neg (mul_le_mul_of_nonneg_left (hn j X) (hu j).le)
  rw [if_neg ha,if_neg ha]
  unfold siteRate
  by_cases hj : j ∈ X.val
  · rw [if_pos hj,if_pos hj,he]
    exact sub_le_sub_left (hn i _) _
  rw [if_neg hj,if_neg hj]
  by_cases ha' : Available G X j
  · rw [birthGradient,dif_pos ha',birthGradient,dif_pos ha',he]
    exact mul_le_mul_of_nonpos_left (sub_le_sub_right (hn i _) _) (neg_nonpos.mpr (hu j).le)
  simp [birthGradient,ha']

omit [Fintype V] in
theorem flip_legal {g : Field G} (hg : Legal G g) : Legal G (flip G σ g) := by
  intro i X h
  simp [flip,hg i X h]

theorem op_bound (hu : ∀ i, 0 < u i) (hs : Signs G σ)
    {C γ : ℝ} (h : LocalBounds G u C γ)
    (g : Field G) (hg : Legal G g) :
    γ * E G u g ≤ ∑ i, ∑ X, hardCore G u X * (u i * (g i X * op G u g i X)) := by
  rw [op_pair G u σ hu hs]
  have hb := h.2 _ (flip_legal G σ hg)
  simpa only [K,E,flip,mul_pow,hs.1,one_mul] using hb

theorem nonpos (hu : ∀ i, 0 < u i) (hs : Signs G σ)
    {C γ : ℝ} (hγ : 0 < γ) (h : LocalBounds G u C γ)
    (g : Field G) (hg : Legal G g)
    (he : ∀ i X, Available G X i → op G u g i X ≤ 0) :
    ∀ i X, g i X ≤ 0 := by
  have hp : Legal G (plus G g) := fun i X hi => by simp [plus,hg i X hi]
  have hb := op_bound G u σ hu hs h _ hp
  have hm : E G u (plus G g) ≤ 0 := by
    apply nonpos_of_mul_nonpos_right _ hγ
    refine hb.trans (sum_nonpos fun i _ => sum_nonpos fun X _ =>
      mul_nonpos_of_nonneg_of_nonpos (hardCore_pos G u hu X).le
      (mul_nonpos_of_nonneg_of_nonpos (hu i).le ?_))
    by_cases hi : 0 < g i X
    · have ha : Available G X i := by by_contra hh; exact hi.ne' (hg i X hh)
      refine mul_nonpos_of_nonneg_of_nonpos (le_max_right _ _) ?_
      exact (sum_le_sum fun j _ => row_plus G u hu g i j X hi.le).trans (he i X ha)
    simp [plus,max_eq_right (le_of_not_gt hi)]
  intro i X
  by_contra! hi
  have hh : ∀ j Y, 0 ≤ hardCore G u Y * (u j * (plus G g j Y)^2) :=
    fun j Y => mul_nonneg (hardCore_pos G u hu Y).le (mul_nonneg (hu j).le (sq_nonneg _))
  have hx : 0 < plus G g i X := hi.trans_le (le_max_left _ _)
  exact (mul_pos (hardCore_pos G u hu X) (mul_pos (hu i) (pow_pos hx 2))).not_le
    (((single_le_sum (fun Y _ => hh i Y) (mem_univ X)).trans
      (single_le_sum (fun j _ => sum_nonneg fun Y _ => hh j Y) (mem_univ i))).trans hm)

theorem comparison (hu : ∀ i, 0 < u i) (hs : Signs G σ)
    {C γ : ℝ} (hγ : 0 < γ) (h : LocalBounds G u C γ)
    (g k : Field G) (hg : Legal G g) (hk : Legal G k)
    (he : ∀ i X, Available G X i → op G u g i X ≤ op G u k i X) :
    ∀ i X, g i X ≤ k i X := by
  have h1 : Legal G (fun i X => 1*g i X+(-1)*k i X) :=
    fun i X hi => by simp [hg i X hi,hk i X hi]
  have h2 := nonpos G u σ hu hs hγ h _ h1 (fun i X hi => by
    rw [op_linear]
    linarith only [he i X hi])
  intro i X
  linarith only [h2 i X]
end
end Transition.Green
#print axioms Transition.Green.comparison