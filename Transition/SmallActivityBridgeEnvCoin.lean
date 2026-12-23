import Mathlib.Probability.ProductMeasure
import Mathlib.MeasureTheory.Measure.Real
namespace Transition.Table.Env.Broadcast
noncomputable section
open Classical Finset Filter MeasureTheory Function
open scoped ENNReal
set_option maxHeartbeats 1200000

variable {V X : Type} [MeasurableSpace X] {p q l : ℝ}
def mix (p : ℝ) (μ ν : Measure X) :=
  ENNReal.ofReal (1-p) • μ + ENNReal.ofReal p • ν

theorem mix_probability (hp : 0 ≤ p) (hu : p ≤ 1) (μ ν : Measure X)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] : IsProbabilityMeasure (mix p μ ν) := by
  constructor
  rw [mix,Measure.add_apply,Measure.smul_apply,Measure.smul_apply,smul_eq_mul,smul_eq_mul,
    measure_univ,measure_univ,mul_one,mul_one,← ENNReal.ofReal_add (sub_nonneg.mpr hu) hp,
    sub_add_cancel,ENNReal.ofReal_one]

theorem mix_real (hp : 0 ≤ p) (hu : p ≤ 1) (μ ν : Measure X)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (A : Set X) :
    (mix p μ ν).real A = (1-p)*μ.real A + p*ν.real A := by
  rw [measureReal_def,mix,Measure.add_apply,Measure.smul_apply,Measure.smul_apply,smul_eq_mul,
    smul_eq_mul,ENNReal.toReal_add
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _))
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)),
    ENNReal.toReal_mul,ENNReal.toReal_mul,ENNReal.toReal_ofReal hp,
    ENNReal.toReal_ofReal (sub_nonneg.mpr hu)]
  rfl

def coin (p : ℝ) := mix p (Measure.dirac false) (Measure.dirac true)

theorem coin_prob (hp : 0 ≤ p) (hu : p ≤ 1) : IsProbabilityMeasure (coin p) :=
  mix_probability hp hu _ _

def force (i : V) (b : Bool) (s : V → Bool) := update s i b

theorem force_meas (i : V) (b : Bool) : Measurable (force i b) := by
  apply measurable_pi_lambda
  intro j
  by_cases h : j = i
  · subst j;simp only [force,update_self];exact measurable_const
  simp only [force,update_of_ne h]
  exact measurable_pi_apply _

theorem resample (hq : 0 ≤ q) (hu : q ≤ 1) [IsProbabilityMeasure (coin q)] (i : V) :
    let μ := Measure.infinitePi (fun _ : V => coin q)
    mix q (μ.map (force i false)) (μ.map (force i true)) = μ := by
  intro μ
  apply Measure.eq_infinitePi
  intro S t ht
  have hm : MeasurableSet (Set.pi (↑S : Set V) t) :=
    MeasurableSet.pi (S.countable_toSet) ht
  rw [mix,Measure.add_apply,Measure.smul_apply,Measure.smul_apply,smul_eq_mul,smul_eq_mul,
    Measure.map_apply (force_meas _ _) hm,Measure.map_apply (force_meas _ _) hm]
  by_cases hi : i ∈ S
  · have he (b) : μ (force i b ⁻¹' (Set.pi (↑S : Set V) t)) =
        (Measure.dirac b) (t i) * ∏ j ∈ S.erase i, coin q (t j) := by
      have hs (s : V → Bool) : s ∈ force i b ⁻¹' (Set.pi (↑S : Set V) t) ↔
          b ∈ t i ∧ s ∈ Set.pi (↑(S.erase i) : Set V) t := by
        simp only [Set.mem_preimage,Set.mem_pi,mem_coe,mem_erase,force]
        refine ⟨fun h => ⟨by simpa using h i hi,fun j hj => by
          simpa [update_of_ne hj.1] using h j hj.2⟩,?_⟩
        rintro ⟨hb,h⟩ j hj
        by_cases hx : j = i
        · subst j;simpa using hb
        rw [update_of_ne hx]
        exact h j ⟨hx,hj⟩
      rw [Measure.dirac_apply' _ (ht i hi)]
      by_cases hb : b ∈ t i
      · rw [Set.indicator_of_mem hb,Pi.one_apply,one_mul,
          show force i b ⁻¹' (Set.pi (↑S : Set V) t) = Set.pi (↑(S.erase i) : Set V) t by
            ext s;rw [hs,and_iff_right hb]]
        exact Measure.infinitePi_pi _ (fun j hj => ht j (mem_erase.mp hj).2)
      rw [Set.indicator_of_not_mem hb,zero_mul,
        show force i b ⁻¹' (Set.pi (↑S : Set V) t) = ∅ by ext s;simp [hs,hb],measure_empty]
    rw [he,he,← mul_assoc,← mul_assoc,← add_mul,← mul_prod_erase S _ hi]
    simp only [coin,mix,Measure.add_apply,Measure.smul_apply,smul_eq_mul]
  have he (b) : μ (force i b ⁻¹' (Set.pi (↑S : Set V) t)) = ∏ j ∈ S, coin q (t j) := by
    rw [show force i b ⁻¹' (Set.pi (↑S : Set V) t) = Set.pi (↑S : Set V) t by
      ext s
      exact forall_congr' fun j => forall_congr' fun hj => by
        rw [force,update_of_ne (show j ≠ i from fun h => hi (h ▸ hj))]]
    exact Measure.infinitePi_pi _ ht
  rw [he,he,← add_mul,← ENNReal.ofReal_add (sub_nonneg.mpr hu) hq,sub_add_cancel,
    ENNReal.ofReal_one,one_mul]

theorem split (hq : 0 ≤ q) (hu : q ≤ 1) [IsProbabilityMeasure (coin q)] (i : V)
    {A : Set (V → Bool)} (hA : MeasurableSet A) :
    let μ := Measure.infinitePi (fun _ : V => coin q)
    μ.real A = (1-q)*μ.real (force i false ⁻¹' A)+q*μ.real (force i true ⁻¹' A) := by
  intro μ
  letI : IsProbabilityMeasure (μ.map (force i false)) :=
    isProbabilityMeasure_map (force_meas _ _).aemeasurable
  letI : IsProbabilityMeasure (μ.map (force i true)) :=
    isProbabilityMeasure_map (force_meas _ _).aemeasurable
  have h := mix_real hq hu (μ.map (force i false)) (μ.map (force i true)) A
  rw [resample hq hu,measureReal_def (μ.map _),Measure.map_apply (force_meas _ _) hA,
    measureReal_def (μ.map _),Measure.map_apply (force_meas _ _) hA] at h
  exact h
end
end Transition.Table.Env.Broadcast
#print axioms Transition.Table.Env.Broadcast.split