import Transition.SmallActivityGreenFiber
import Transition.SmallActivityGreenSpin
namespace Transition.Green
open P8Hardcore Finset Real Local
noncomputable section
open Classical
set_option maxHeartbeats 950000
variable {n : ℕ} (G : Graph n) (u : Fin n → ℝ) (c : Fin n)
open scoped Sym2
variable {W : Type} (A : SimpleGraph W) (e : Fin n → W)

def Dcost (d : ℕ) (K θ : ℝ) := 2+2*(K/θ)^2*d
def fullCost (d : ℕ) (K θ : ℝ) :=
  2*(2*(K+K) + (3^(d+1))^2*(2*Dcost d K θ/θ))

def combine (d : ℕ) (m r : Fin n → Fin n → ℝ) (i j : Fin n) :=
  m i j + r i j +
    (3^(d+1))^2 * (responseVector G m c i * responseVector G m c j)

theorem combined_certified {d : ℕ} (hd : DegreeLE G d)
    (he : ∀ i j, G.Adj i j → A.Adj (e i) (e j))
    {K θ : ℝ} (hK : 0 < K) (hθ : 0 < θ) (hθ' : θ ≤ 1)
    {m r : Fin n → Fin n → ℝ}
    (hm : Certified A e m K θ) (hr : Certified A e r K θ) :
    Certified A e (combine G c d m r) (fullCost d K θ) (√θ) := by
  let v := responseVector G m c
  have hv : ∀ i, 0 ≤ v i := by
    intro i
    refine add_nonneg ?_ (sum_nonneg fun j _ => mul_nonneg (hm.1 i j) ?_) <;>
      split <;> norm_num
  have ht := response_decay G A e hd he hθ hθ' hm.2.2 c
  have hb : Certified A e (fun i j => v i*v j) (2*Dcost d K θ/θ) (√θ) :=
    ⟨fun i j => mul_nonneg (hv i) (hv j),fun i j => mul_comm _ _,
      rank_bound A e v (e c) hθ hθ' ht⟩
  have hsum := certified_add A e hK.le hK.le hm hr
  have hθ'' : θ ≤ √θ := by nlinarith [sq_sqrt hθ.le,sqrt_nonneg θ]
  have hsum' : Certified A e (fun i j => m i j + r i j) (2*(K+K)) (√θ) :=
    ⟨hsum.1,hsum.2.1,decay_mono A e (by positivity) hθ.le hθ'' hsum.2.2⟩
  have hcost : 0 ≤ Dcost d K θ := by unfold Dcost; positivity
  exact certified_add A e (by positivity) (by positivity) hsum'
    (certified_scale A e (sq_nonneg (3^(d+1):ℝ)) hb)

theorem combined_bil (d : ℕ) (m r : Fin n → Fin n → ℝ) (a b : Fin n → ℝ) :
    bil (combine G c d m r) a b = bil m a b + bil r a b +
      (3^(d+1) * ∑ i, a i * responseVector G m c i) *
      (3^(d+1) * ∑ i, b i * responseVector G m c i) := by
  rw [mul_sum _ _ (3^(d+1):ℝ),sum_mul]
  simp only [bil,combine,mul_sum,← sum_add_distrib]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring

theorem combined_dom {d : ℕ} (hd : DegreeLE G d)
    (hu : ∀ i, 0 < u i) (hu' : ∀ i, u i ≤ 1.05)
    {m r : Fin n → Fin n → ℝ}
    (hm : Dominates G (absent G u c) m) (hr : Dominates G (present G u c) r) :
    Dominates G (hardCore G u) (combine G c d m r) := by
  intro a b f g hf hg
  obtain ⟨h0,h1,hh⟩ := masses G u c hu
  have h0' : weightZero G u c ≤ 1 := by linarith
  have h1' : weightOne G u c ≤ 1 := by linarith
  have hx := change_bound G u c hd hu hu' hm hf
  have hy := change_bound G u c hd hu hu' hm hg
  rw [cov_split G u c hu,combined_bil]
  refine (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add ?_ ?_)) ?_)
  · rw [abs_mul,abs_of_pos h0]
    exact (mul_le_of_le_one_left (abs_nonneg _) h0').trans (hm _ _ _ _ hf hg)
  · rw [abs_mul,abs_of_pos h1]
    exact (mul_le_of_le_one_left (abs_nonneg _) h1').trans (hr _ _ _ _ hf hg)
  rw [abs_mul,abs_of_pos (mul_pos h0 h1)]
  refine (mul_le_of_le_one_left (abs_nonneg _) ((mul_le_of_le_one_right h0.le h1').trans h0')).trans ?_
  rw [abs_mul]
  exact mul_le_mul hx hy (abs_nonneg _) ((abs_nonneg _).trans hx)

theorem punctured_covariance {d : ℕ} (hd : DegreeLE G d)
    (he : ∀ i j, G.Adj i j → A.Adj (e i) (e j))
    (hu : ∀ i, 0 < u i) (hu' : ∀ i, u i ≤ 1.05)
    {C γ η : ℝ} (hγ : 0 < γ) (hη : 0 ≤ η) (hsmall : η*(2*d) ≤ γ/2)
    {v : Fin n} (hf : (G.deleteEdges {s(c,v)}).IsAcyclic)
    (h : ∀ X : State G, LocalBounds (Residual G (exceptSite c) X)
      (fun i => u i.val) C γ) :
    ∃ m, Certified A e m (fullCost d (8/γ) ((1+η)⁻¹)) (√((1+η)⁻¹)) ∧
      Dominates G (hardCore G u) m := by
  have step (X) := forest_pin G u A e hd he hu hu' hγ hη hsmall
    (exceptSite c) X (forest_except G c hf X) (h X)
  obtain ⟨m,hm,h0⟩ := step (emptyState G)
  obtain ⟨r,hr,h1⟩ := step (point G c)
  have ht : (1+η)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
  refine ⟨combine G c d m r,combined_certified G c A e hd he (by positivity)
    (by positivity) ht hm hr,combined_dom G u c hd hu hu' h0 h1⟩
end
end Transition.Green
#print axioms Transition.Green.punctured_covariance