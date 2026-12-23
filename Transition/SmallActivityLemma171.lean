import Transition.SmallActivitySemantic151
import Transition.SmallActivitySemantic81
import Transition.SmallActivityMarkAsymptotic
namespace Transition.RandomMark
open P8Hardcore Finset Real
noncomputable section
open Classical
set_option maxHeartbeats 950000

open Local Smooth Relative Filter Topology Part

variable {d L : ℕ} {C P : ℝ} {n : ℕ → ℕ} {G : ∀ i, Graph (n i)} {z α : ℕ → ℝ}
  {f t : ∀ i, State (G i) → ℝ}

theorem uniform_moments (hd : 3 ≤ d) (hC : 1 ≤ C) (hP : 0 ≤ P)
    (hn : Tendsto n atTop atTop) (ha : Tendsto α atTop (𝓝 0))
    (hh : Hosts n G) (hp : Prepared d L C P n G z α f t)
    (hq : Tendsto (fun i => second (G i) (uniform n z i) (f i) /
      ((n i:ℝ)*A (G i) (uniform n z i) (f i))) atTop (𝓝 0)) (s : ℕ) :
    let M := markConst d (L+1) P C (2*C^2)
    ∀ᶠ i in atTop,
      let u := uniform n z i
      let a := A (G i) u (f i)
      moment (G i) u (f i) s ≤ 2*M*a ∧
        Trunc.Ht (G i) u (birthGradient (G i) (f i)) s ≤ (4*M+2*C^2)*a := by
  intro M
  have hc : 0 < C := lt_of_lt_of_le zero_lt_one hC
  let θ := min ((1/2)/(2*C^2)) (1/(2*C^2*((d:ℝ)+1)^s))
  have ht : 0 < θ := by unfold θ;positivity
  have ht1 : θ*(2*C^2) ≤ 1/2 := (le_div_iff₀ (by positivity : 0 < 2*C^2)).mp (min_le_left _ _)
  have ht2 : θ*(2*C^2*((d:ℝ)+1)^s) ≤ 1 := (le_div_iff₀ (by positivity : 0 < 2*C^2*((d:ℝ)+1)^s)).mp
    (min_le_right _ _)
  filter_upwards [hp,mark_eventually hd hC hP hn ha hh hp hq ht ht1 s] with i hi h1
  obtain ⟨he,hest,_⟩ := hi
  let u := uniform n z i
  have hu (j) : 0 < u j := activity hd he
  have hf (X) := (he.2.2.2.2.2.2 X).1
  have hr : RatioUpper (G i) (f i) C := fun X j h => (hest.1 X j h).2.1
  have hv := scoreBound (G i) u (f i) hu (fun _ => he.2.2.1) hf hr hC
  have had : Admissible (G i) u (f i) θ :=
    ⟨ht.le,fun X j => (mul_le_mul_of_nonneg_left (hv X j) ht.le).trans ht1⟩
  have h2 := lower_moment (G i) u (f i) hu had he.1 hv (by positivity) ht2
  have h3 : moment (G i) u (f i) s ≤ 2*M*A (G i) u (f i) := by
    apply le_of_mul_le_mul_left _ ht
    exact h2.trans ((mul_le_mul_of_nonneg_left h1 (by norm_num : (0:ℝ) ≤ 2)).trans_eq
      (by unfold M u;ring))
  have h4 : J (G i) u (f i) ≤ C*A (G i) u (f i) := hest.2.2
  exact ⟨h3,(Ht_moment (G i) u (f i) hu hf hc.le hr s).trans
    ((add_le_add (mul_le_mul_of_nonneg_left h3 (by norm_num : (0:ℝ) ≤ 2))
      (mul_le_mul_of_nonneg_left h4 (by positivity : 0 ≤ 2*C))).trans_eq (by ring))⟩

theorem smoothing_constants (hd : 3 ≤ d) :
    ∃ (L : ℕ) (P : ℝ), 0 < P ∧ ∀ (m : ℕ) (H : Graph m) (z α : ℝ)
    (g t : State H → ℝ), Euler H g t d z α → Smoothing H (fun _ => z) L P := by
  have h0 : 3 ≤ (d:ℝ) := by exact_mod_cast hd
  have h : 0 < (d:ℝ) := by linarith
  obtain ⟨L,P,hP,hsm⟩ := lemma161_proved d hd (1/(2*d)) (by positivity)
    ((div_le_iff₀ (by positivity)).mpr (by linarith)) (1/2) (by norm_num)
  refine ⟨L,P,hP,?_⟩
  intro m H z α g t he B hb f
  rw [root_eq]
  exact hsm m H _ he.1 (fun _ => ⟨he.2.1,he.2.2.1⟩) B hb f

def EventualMoments : Prop :=
  ∀ d : ℕ, 3 ≤ d → ∃ C D : ℝ, 0 < C ∧ 0 < D ∧
    ∀ (n : ℕ → ℕ) (G : ∀ k, Graph (n k)) (z α : ℕ → ℝ)
      (f t : ∀ k, State (G k) → ℝ), Tendsto n atTop atTop →
      Tendsto α atTop (𝓝 0) → Hosts n G →
      (∀ᶠ k in atTop, Euler (G k) (f k) (t k) d (z k) (α k)) →
      ∀ s : ℕ, ∀ᶠ k in atTop,
        let u := uniform n z k
        let a := A (G k) u (f k)
        moment (G k) u (f k) s ≤ C*a ∧
          Trunc.Ht (G k) u (birthGradient (G k) (f k)) s ≤ D*a

theorem eventual_moments : EventualMoments := by
  intro d hd
  obtain ⟨C,hC,h15⟩ := lemma151_proved d hd
  obtain ⟨L,P,hP,hsm⟩ := smoothing_constants hd
  let M := markConst d (L+1) P C (2*C^2)
  have hc : 0 < C := lt_of_lt_of_le zero_lt_one hC
  have hm : 0 < M := by unfold M markConst baseError;positivity
  refine ⟨2*M,4*M+2*C^2,by positivity,by positivity,?_⟩
  intro n G z α f t hn ha hh he s
  obtain ⟨hest,_,hq⟩ := h15 n G z α f t hn ha he
  have hp : Prepared d L C P n G z α f t := by
    filter_upwards [he,hest] with i hi he'
    exact ⟨hi,he',hsm _ _ _ _ _ _ hi⟩
  exact uniform_moments hd hC hP.le hn ha hh hp hq s
end
end Transition.RandomMark

namespace Transition
open P8Hardcore Finset Real Local Relative RandomMark Filter Topology
noncomputable section
open Classical
def Lemma171 : Prop :=
  ∀ d : ℕ, 3 ≤ d → ∃ C D : ℝ, 0 < C ∧ 0 < D ∧
    ∀ (n : ℕ → ℕ) (G : ∀ k, Graph (n k)) (z α : ℕ → ℝ)
      (f t : ∀ k, State (G k) → ℝ), Tendsto n atTop atTop →
      Tendsto α atTop (𝓝 0) → Hosts n G →
      (∀ᶠ k in atTop, Euler (G k) (f k) (t k) d (z k) (α k)) →
      ∀ s : ℕ, 1 ≤ s →
        let u := RandomMark.uniform n z
        let a := fun k => A (G k) (u k) (f k)
        limsup (fun k => moment (G k) (u k) (f k) s / a k) atTop ≤ C ∧
          limsup (fun k => Trunc.Ht (G k) (u k) (birthGradient (G k) (f k)) s / a k) atTop ≤ D

theorem lemma171_proved : Lemma171 := by
  intro d hd
  obtain ⟨C,D,hC,hD,hh⟩ := eventual_moments d hd
  refine ⟨C,D,hC,hD,?_⟩
  intro n G z α f t hn ha hg he s _ u a
  have hp := hh n G z α f t hn ha hg he s
  have h0 : ∀ᶠ k in atTop, 0 < a k ∧ 0 ≤ moment (G k) (u k) (f k) s ∧
      0 ≤ Trunc.Ht (G k) (u k) (birthGradient (G k) (f k)) s := by
    filter_upwards [he] with k hk
    have hu (i) : 0 < u k i := activity hd hk
    refine ⟨hk.2.2.2.2.2.1,?_,Trunc.Ht_nn _ _ _ _ hu⟩
    unfold moment mean tilt scoreSum
    exact sum_nonneg fun X _ => mul_nonneg (mul_nonneg (sq_nonneg _) (hardCore_pos (G k) (u k) hu X).le)
      (sum_nonneg fun _ _ => mul_nonneg (sq_nonneg _) (sum_nonneg fun _ _ => sq_nonneg _))
  constructor
  · exact limsup_le_of_le (isCoboundedUnder_le_of_eventually_le _
      (h0.mono fun _ h => div_nonneg h.2.1 h.1.le))
      ((hp.and h0).mono fun _ h => (div_le_iff₀ h.2.1).mpr h.1.1)
  exact limsup_le_of_le (isCoboundedUnder_le_of_eventually_le _
    (h0.mono fun _ h => div_nonneg h.2.2 h.1.le))
    ((hp.and h0).mono fun _ h => (div_le_iff₀ h.2.1).mpr h.1.2)
end
end Transition
#print axioms Transition.RandomMark.eventual_moments
#print axioms Transition.lemma171_proved
namespace Transition
open P8Hardcore Finset Real Local Filter Topology
noncomputable section
open Classical
set_option maxHeartbeats 1200000

namespace Native171
variable {n : ℕ} (G : Graph n) (z : ℝ) (f : State G → ℝ)

def localMoment (s : ℕ) :=
  ∑ X, (f X^2 * Native91.law G (fun _ => z) X) *
    ∑ i, Native151.U G z f i X ^ 2 *
      ∑ j ∈ univ.filter (fun j => ∃ p : G.Walk i j, p.length ≤ s), Native151.U G z f j X ^ 2

def grad (i : Fin n) (X : State G) :=
  if hi : Available G X i then f (insertState G X i hi)-f X else 0

def H (s : ℕ) :=
  ∑ i, ∑ j ∈ univ.filter (fun j => ∃ p : G.Walk i j, p.length ≤ s),
    ∑ X, Native91.law G (fun _ => z) X *
      (if i ≠ j ∧ ¬ G.Adj i j then z*z*
        (if hj : Available G X j then grad G f i (insertState G X j hj) - grad G f i X else 0)^2
       else 0)

theorem H_eq (s : ℕ) : H G z f s = Trunc.Ht G (fun _ => z) (birthGradient G f) s := by
  rw [Trunc.Ht_ball]
  unfold H mean
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => sum_congr rfl fun X _ => ?_
  by_cases hi : i ≠ j ∧ ¬ G.Adj i j
  · rw [if_pos hi,diffTerm,if_pos hi]
    rfl
  rw [if_neg hi,diffTerm,if_neg hi]
  rfl

def graphs (n : ℕ → ℕ) (G : ∀ k, Graph (n k)) :=
  ∀ R : ℕ, ∀ η : ℝ, 0 < η → ∃ ρ : ℝ, 0 < ρ ∧
    ∀ᶠ k in atTop, Native81.spatial (G k) R ∧ Native81.sparse (G k) η (ρ*n k)

theorem host {n : ℕ → ℕ} {G : ∀ k, Graph (n k)} (h : graphs n G) :
    RandomMark.Hosts n G := by
  intro R η hη
  obtain ⟨ρ,hρ,h⟩ := h R η hη
  exact ⟨ρ,hρ,h.mono fun k hk => ⟨hk.1,Native81.edge_of _ hk.2⟩⟩
end Native171

def Lemma171Semantic : Prop :=
  ∀ d : ℕ, 3 ≤ d → ∃ C D : ℝ, 0 < C ∧ 0 < D ∧
    ∀ (n : ℕ → ℕ) (G : ∀ k, Graph (n k)) (z α : ℕ → ℝ)
      (f t : ∀ k, State (G k) → ℝ), Tendsto n atTop atTop →
      Tendsto α atTop (𝓝 0) → Native171.graphs n G →
      (∀ᶠ k in atTop, Native151.data (G k) (z k) (f k) d (α k) (t k)) →
      ∀ s : ℕ, 1 ≤ s →
        let a := fun k => Native151.D (G k) (z k) (f k)
        limsup (fun k => Native171.localMoment (G k) (z k) (f k) s / a k) atTop ≤ C ∧
          limsup (fun k => Native171.H (G k) (z k) (f k) s / a k) atTop ≤ D

theorem lemma171_semantic_of (root : Lemma171) : Lemma171Semantic := by
  intro d hd
  obtain ⟨C,D,hC,hD,h⟩ := root d hd
  refine ⟨C,D,hC,hD,?_⟩
  intro n G z α f t hn ha hg he s hs
  simp only [Native171.H_eq]
  exact h n G z α f t hn ha (Native171.host hg)
    (he.mono fun i hi => Native151.euler _ _ _ hd hi) s hs

theorem lemma171_semantic_proved : Lemma171Semantic := lemma171_semantic_of lemma171_proved
end
end Transition
#print axioms Transition.lemma171_semantic_proved