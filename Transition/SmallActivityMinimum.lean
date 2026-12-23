import Transition.SmallActivityGauge
import Mathlib.Topology.MetricSpace.ProperSpace
import Mathlib.Analysis.Normed.Module.FiniteDimension
namespace Transition.Local
open P8Hardcore Finset
noncomputable section
open Classical
set_option maxHeartbeats 500000
variable {V : Type} [Fintype V] (G : SimpleGraph V) (u : V → ℝ)

def sphere : Set (Field G) := Metric.sphere 0 1 ∩ {g | Legal G g}

theorem compact_sphere : IsCompact (sphere G) := by
  unfold sphere
  refine (isCompact_sphere _ _).inter_right ?_
  have he : {g | Legal G g} =
      ⋂ i, ⋂ X, ⋂ (_ : ¬ Available G X i), {g : Field G | g i X = 0} := by
    ext g
    simp [Legal]
  rw [he]
  exact isClosed_iInter fun i => isClosed_iInter fun X => isClosed_iInter fun _ =>
    isClosed_eq ((continuous_apply X).comp (continuous_apply i)) continuous_const

theorem E_pos (hu : ∀ i, 0 < u i) {g : Field G} (hne : g ≠ 0) :
    0 < E G u g := by
  obtain ⟨i,X,h⟩ : ∃ i X, g i X ≠ 0 := by
    by_contra! hh
    exact hne (funext fun i => funext (hh i))
  have hh (j Y) : 0 ≤ hardCore G u Y * (u j * g j Y ^ 2) :=
    mul_nonneg (hardCore_pos G u hu Y).le (mul_nonneg (hu j).le (sq_nonneg _))
  exact (mul_pos (hardCore_pos G u hu X) (mul_pos (hu i) (sq_pos_of_ne_zero h))).trans_le
    ((single_le_sum (fun Y _ => hh i Y) (mem_univ X)).trans
      (single_le_sum (fun j _ => sum_nonneg fun Y _ => hh j Y) (mem_univ i)))

theorem continuous_E : Continuous (E G u) := by
  unfold E
  fun_prop

theorem continuous_K : Continuous (K G u) := by
  unfold K fieldSum
  refine continuous_finset_sum _ fun i _ => continuous_finset_sum _ fun j _ =>
    continuous_finset_sum _ fun X _ => continuous_const.mul ?_
  by_cases he : i = j
  · simp only [polar,if_pos he]
    fun_prop
  by_cases ha : G.Adj i j
  · simp only [polar,if_neg he,if_pos ha]
    fun_prop
  by_cases hj : Available G X j
  · simp only [polar,if_neg he,if_neg ha,birthGradient,dif_pos hj]
    fun_prop
  · simp only [polar,if_neg he,if_neg ha,birthGradient,dif_neg hj]
    exact continuous_const

theorem scale_E (g : Field G) (t : ℝ) : E G u (t • g) = t^2 * E G u g := by
  simp only [E,mul_sum,Pi.smul_apply,smul_eq_mul]
  exact sum_congr rfl fun i _ => sum_congr rfl fun X _ => by ring

theorem scale_K (g : Field G) (t : ℝ) : K G u (t • g) = t^2 * K G u g := by
  simp only [K,fieldSum,mul_sum]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => sum_congr rfl fun X _ => ?_
  by_cases hj : Available G X j <;>
    simp only [polar,birthGradient,hj,Pi.smul_apply,smul_eq_mul] <;>
    split_ifs <;> ring

theorem normalize_field {g : Field G} (hg : Legal G g) (hne : g ≠ 0) :
    ∃ h ∈ sphere G, K G u h / E G u h = K G u g / E G u g := by
  have hp := norm_pos_iff.mpr hne
  refine ⟨‖g‖⁻¹ • g,⟨?_,?_⟩,?_⟩
  · rw [Metric.mem_sphere,dist_zero_right,norm_smul,Real.norm_eq_abs,
      abs_of_nonneg (inv_nonneg.mpr hp.le),inv_mul_cancel₀ hp.ne']
  · intro i X h
    simp [hg i X h]
  · rw [scale_E,scale_K,mul_div_mul_left _ _ (pow_ne_zero _ (inv_ne_zero hp.ne'))]

theorem attained (hu : ∀ i, 0 < u i) {g : Field G} (hg : Legal G g) (hne : g ≠ 0) :
    ∃ (r : ℝ) (h : Field G), Legal G h ∧ h ≠ 0 ∧ K G u h = r * E G u h ∧
      ∀ k : Field G, Legal G k → r * E G u k ≤ K G u k := by
  obtain ⟨g',hg',_⟩ := normalize_field G u hg hne
  have hpos (h) (hh : h ∈ sphere G) : h ≠ 0 := by
    have hn := hh.1
    intro hz
    simp [hz] at hn
  have hc : ContinuousOn (fun h => K G u h / E G u h) (sphere G) :=
    (continuous_K G u).continuousOn.div (continuous_E G u).continuousOn fun h hh =>
      (E_pos G u hu (hpos h hh)).ne'
  obtain ⟨h,hh,hmin⟩ := (compact_sphere G).exists_isMinOn ⟨g',hg'⟩ hc
  refine ⟨K G u h / E G u h,h,hh.2,hpos _ hh,?_,?_⟩
  · rw [div_mul_cancel₀ _ (E_pos G u hu (hpos h hh)).ne']
  intro k hk
  by_cases h0 : k = 0
  · rw [h0,show (0 : Field G) = (0:ℝ) • g by rw [zero_smul],scale_E,scale_K]
    norm_num
  obtain ⟨k',hk',he⟩ := normalize_field G u hk h0
  exact (le_div_iff₀ (E_pos G u hu h0)).mp ((hmin hk').trans_eq he)

end
end Transition.Local
