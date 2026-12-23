import Transition.SmallActivityGreenKernel
namespace Transition.Green
open P8Hardcore Finset Real Local
noncomputable section
open Classical
set_option maxHeartbeats 850000
variable {V : Type} [Fintype V] (G : SimpleGraph V) (u σ : V → ℝ)

def M (hu : ∀ i, 0 < u i) (i z : V) : ℝ :=
  ∑ X, hardCore G u X * (u i * kernel G u σ hu z i X)

def cov (f h : State G → ℝ) :=
  mean (hardCore G u) (fun X => f X * h X) -
  mean (hardCore G u) f * mean (hardCore G u) h

def control (a : V → ℝ) (f : State G → ℝ) :=
  ∀ i X, |birthGradient G f i X| ≤ a i

omit [Fintype V] in
theorem abs_sign (hs : Signs G σ) (i : V) : |σ i| = 1 := by
  rw [← sqrt_sq_eq_abs,hs.1,sqrt_one]

theorem cov_symm (f h : State G → ℝ) : cov G u f h = cov G u h f := by
  rw [cov,cov,show (fun X => f X * h X) = (fun X => h X * f X) from funext fun X => mul_comm _ _,
    mul_comm (mean _ f)]

theorem cov_repr (hu : ∀ i, 0 < u i) (hs : Signs G σ) (f h : State G → ℝ) :
    cov G u f h = ∑ i, ∑ X, hardCore G u X *
      (u i * (σ i * birthGradient G f i X * response G u σ hu h i X)) := by
  have he : cov G u f h = mean (hardCore G u)
      (fun X => f X * negativeGenerator G u (solution G u hu h) X) := by
    unfold cov mean
    simp_rw [solution_eq]
    simp only [mean,mul_sub,mul_assoc,sum_sub_distrib,sum_mul]
  rw [he,generator_integration_by_parts G u hu,birthBilinear,sum_comm (s := (univ : Finset V))]
  refine sum_congr rfl fun X _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun i _ => ?_
  unfold response flip
  rw [mul_mul_mul_comm (σ i) _ (σ i),← sq,hs.1,one_mul]
  by_cases hi : Available G X i <;> simp [birthGradient,hi]

theorem M_cov (hu : ∀ i, 0 < u i) (hs : Signs G σ) (i z : V) :
    M G u σ hu i z = cov G u (coordinate G σ i) (coordinate G σ z) := by
  rw [cov_repr G u σ hu hs]
  symm
  rw [sum_eq_single i]
  · refine sum_congr rfl fun X _ => ?_
    by_cases hi : Available G X i
    · simp only [birthGradient,dif_pos hi,coordinate,insertState,mem_insert_self,if_true,
        if_neg hi.1,sub_zero,← sq,hs.1,one_mul]
      rfl
    have hh : response G u σ hu (coordinate G σ z) i X = 0 :=
      legal_response G u σ hu _ _ _ hi
    simp [kernel,hh]
  · intro j _ hj
    refine sum_eq_zero fun X _ => ?_
    by_cases hj' : Available G X j <;> simp [birthGradient,hj',coordinate,insertState,Ne.symm hj]
  simp

theorem M_symm (hu : ∀ i, 0 < u i) (hs : Signs G σ) (i z : V) :
    M G u σ hu i z = M G u σ hu z i := by rw [M_cov G u σ hu hs,M_cov G u σ hu hs,cov_symm]

theorem M_nonneg (hu : ∀ i, 0 < u i) (hs : Signs G σ)
    {C γ : ℝ} (hγ : 0 < γ) (h : LocalBounds G u C γ) (i z : V) :
    0 ≤ M G u σ hu i z :=
  sum_nonneg fun X _ => mul_nonneg (hardCore_pos G u hu X).le
    (mul_nonneg (hu i).le (kernel_pos G u σ hu hs hγ h z i X))

theorem response_bound (hu : ∀ i, 0 < u i) (hs : Signs G σ)
    {C γ : ℝ} (hγ : 0 < γ) (h : LocalBounds G u C γ)
    {a : V → ℝ} {f : State G → ℝ} (hf : control G a f) (i : V) (X : State G) :
    |response G u σ hu f i X| ≤ ∑ z, a z * kernel G u σ hu z i X := by
  let g := response G u σ hu f
  let k := blend G (fun _ z => a z) (kernel G u σ hu)
  have hk : Legal G k := legal_blend G _ _ (fun _ => legal_response G u σ hu _)
  have hh (j Y) (hj : Available G Y j) : |op G u g j Y| ≤ op G u k j Y := by
    unfold k g
    rw [op_kernel_blend G u σ hu hs _ _ _ hj,response_eq G u σ hu hs _ j Y hj,
      abs_mul,abs_sign G σ hs,one_mul]
    simpa using hf j Y
  have hp : Legal G g := legal_response G u σ hu _
  have hn : Legal G (fun j Y => (-1)*g j Y+0*g j Y) :=
    fun j Y hj => by simp [hp j Y hj]
  have hl := comparison G u σ hu hs hγ h _ _ hn hk (fun j Y hj => by
    rw [op_linear]
    linarith only [(abs_le.mp (hh j Y hj)).1]) i X
  change |g i X| ≤ k i X
  exact abs_le.mpr ⟨by linarith only [hl], comparison G u σ hu hs hγ h _ _ hp hk
    (fun j Y hj => (abs_le.mp (hh j Y hj)).2) i X⟩

theorem cov_bound (hu : ∀ i, 0 < u i) (hs : Signs G σ)
    {C γ : ℝ} (hγ : 0 < γ) (h : LocalBounds G u C γ)
    {a b : V → ℝ} {f g : State G → ℝ} (hf : control G a f) (hg : control G b g) :
    |cov G u f g| ≤ ∑ i, ∑ z, a i * b z * M G u σ hu i z := by
  rw [cov_repr G u σ hu hs]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => ?_)
  have ha : 0 ≤ a i := (abs_nonneg _).trans (hf i (emptyState G))
  refine (abs_sum_le_sum_abs _ _).trans (le_trans (b := ∑ X, hardCore G u X *
    (u i * (a i * ∑ z, b z * kernel G u σ hu z i X))) ?_ ?_)
  · refine sum_le_sum fun X _ => ?_
    simp only [abs_mul,abs_of_pos (hardCore_pos G u hu X),abs_of_pos (hu i),
      abs_sign G σ hs,one_mul]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (mul_le_mul
      (hf i X) (response_bound G u σ hu hs hγ h hg i X) (abs_nonneg _) ha)
        (hu i).le) (hardCore_pos G u hu X).le
  apply le_of_eq
  simp only [M,mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun z _ => sum_congr rfl fun X _ => by ring
end
end Transition.Green
#print axioms Transition.Green.M_cov
#print axioms Transition.Green.response_bound
#print axioms Transition.Green.cov_bound