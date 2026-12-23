import Transition.SmallActivityGreenCycle
import Transition.SmallActivityGreenMove
namespace Transition.Green
open P8Hardcore Finset Real Local
noncomputable section
open Classical
set_option maxHeartbeats 850000
variable {V : Type} [Fintype V] (G : SimpleGraph V) (u σ : V → ℝ)

def Estimate (d : ℕ) (a K θ : ℝ) :=
  ∀ (T : Type) [Fintype T] (H : SimpleGraph T) (w : T → ℝ),
    DegreeLE H d → SingleCycle H → (∀ i, a ≤ w i ∧ w i ≤ 1.05) →
    ∀ (W : Type) (A : SimpleGraph W) (e : T → W),
      (∀ i j, H.Adj i j → A.Adj (e i) (e j)) →
        ∃ m, Certified A e m K θ ∧ BoundBy H w m

theorem estimate_transfer {d : ℕ} {a K θ : ℝ}
    (h : ∀ (n : ℕ) (H : Graph n) (w : Fin n → ℝ),
      DegreeLE H d → SingleCycle H → (∀ i, a ≤ w i ∧ w i ≤ 1.05) →
      ∀ (W : Type) (J : SimpleGraph W) (v : Fin n → W),
        (∀ i j, H.Adj i j → J.Adj (v i) (v j)) →
        ∃ m, Certified J v m K θ ∧ BoundBy H w m) :
    Estimate d a K θ := by
  intro T hT H w hd hs hw W J v hv
  let r := (Fintype.equivFin T).symm
  obtain ⟨m,hc,hb⟩ := h _ _ (w ∘ r) (degree_comap H r r.injective hd)
    (cycle_comap H r r.injective hs) (fun i => hw _) W J (v ∘ r)
    (fun _ _ ha => hv _ _ ha)
  exact ⟨move r m,move_certified J v r hc,move_bound H w r hb⟩

theorem forest_upgrade {W : Type} (A : SimpleGraph W) (e : V → W)
    {K θ : ℝ} {d : ℕ} (hK : 0 < K) (hθ : 0 < θ) (hθ' : θ ≤ 1)
    {m : V → V → ℝ} (hm : LocalCovariance G u A e K θ m) :
    Certified A e m (fullCost d K θ) (√θ) ∧ BoundBy G u m := by
  have hs : θ ≤ √θ := by nlinarith [sq_sqrt hθ.le,sqrt_nonneg θ]
  have hh : K ≤ fullCost d K θ := by
    have hc : 0 ≤ (3^(d+1))^2 * (2*Dcost d K θ/θ) := by unfold Dcost;positivity
    unfold fullCost
    linarith
  refine ⟨⟨hm.1,hm.2.1,?_⟩,hm.2.2.1⟩
  intro k a
  refine (hm.2.2.2 k a).trans (mul_le_mul_of_nonneg_right ?_
    (sum_nonneg fun _ _ => sq_nonneg _))
  exact pow_le_pow_left₀ (by positivity) (mul_le_mul hh
    (pow_le_pow_left₀ hθ.le hs k) (by positivity) (hK.le.trans hh)) 2

theorem dominates_bound {n : ℕ} (J : Graph n) (v : Fin n → ℝ)
    {m : Fin n → Fin n → ℝ} (hm : Dominates J (hardCore J v) m) :
    BoundBy J v m := by
  intro a b f g hf hg
  let D (I : Fintype (State J)) := @mean _ I (hardCore J v) (fun X => f X * g X) -
    @mean _ I (hardCore J v) f * @mean _ I (hardCore J v) g
  have he : covAt J (hardCore J v) f g = cov J v f g :=
    congrArg D (Small.stateFintype_eq J)
  rw [← he]
  exact hm _ _ _ _ hf hg

theorem uniform_single {d : ℕ} {a : ℝ} (hd : 3 ≤ d) (ha : 0 < a) (ha' : a ≤ 1) :
    ∃ K θ : ℝ, 0 < K ∧ 0 < θ ∧ θ < 1 ∧ Estimate d a K θ := by
  obtain ⟨C,γ,_,hγ,h⟩ := uniform_bounds hd ha ha'
  have hd' : 0 < (d:ℝ) := Nat.cast_pos.mpr (by omega)
  let η := γ/(4*d)
  let θ := (1+η)⁻¹
  let K := 8/γ
  have hη : 0 < η := by unfold η;positivity
  have hs : η*(2*d) ≤ γ/2 := le_of_eq (by unfold η;field_simp <;> ring)
  have hθ : 0 < θ := by unfold θ;positivity
  have hθ' : θ < 1 := inv_lt_one_of_one_lt₀ (by linarith)
  have hK : 0 < K := by unfold K;positivity
  refine ⟨fullCost d K θ,√θ,by unfold fullCost Dcost;positivity,
    by positivity,by nlinarith [sq_sqrt hθ.le,sqrt_nonneg θ],estimate_transfer ?_⟩
  intro n J w hJ hj hw W A e he
  have hp (i) := ha.trans_le (hw i).1
  have hu' (i) := (hw i).2
  rcases hj with hf|⟨c,v,hf⟩
  · obtain ⟨m,hm⟩ := forest_covariance J w A e hJ hp hu' hf hγ
      (h _ J hJ (.inl hf) w hw) hη.le hs he
    exact ⟨m,forest_upgrade J w A e hK hθ hθ'.le hm⟩
  have hh (X) : LocalBounds (Residual J (exceptSite c) X) (fun i => w i.val) C γ :=
    h _ _ (degree_comap J _ Subtype.val_injective hJ)
      (.inl (forest_except J c hf X)) _ (fun i => hw i.val)
  obtain ⟨m,hm,hb⟩ := punctured_covariance J w c A e hJ he hp hu' hγ hη.le hs hf hh
  exact ⟨m,hm,dominates_bound J w hb⟩
end
end Transition.Green
#print axioms Transition.Green.uniform_single