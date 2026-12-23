import Transition.SmallActivityBridgeEnvUniform
import Transition.BranchHeapSpinSemantic
import Transition.BranchHeapControl
namespace Transition.Table.Env
noncomputable section
open Classical Finset Filter MeasureTheory BranchHeap BranchCube Real
open scoped Topology ENNReal
set_option maxHeartbeats 1400000

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
  {b : ℕ} {a l q L δ : ℝ} {ρ : Measure Branch}

theorem conditional_sq (ha : μ.real Set.univ = a) (h : 0 < a)
    {g : Ω → ℝ} (hg : MemLp g 2 μ) :
    ((∫ x, g x ∂μ)/a)^2 ≤ (∫ x, (g x)^2 ∂μ)/a := by
  let m := (∫ x, g x ∂μ)/a
  have hi := hg.integrable (by norm_num)
  have hd : 0 ≤ ∫ x, (g x)^2 - (2*m)*g x + m^2 ∂μ :=
    integral_nonneg fun x => by
      change 0 ≤ (g x)^2 - (2*m)*g x + m^2
      nlinarith only [sq_nonneg (g x - m)]
  have hu : Integrable (fun x => (g x)^2 - (2*m)*g x) μ := hg.integrable_sq.sub (hi.const_mul _)
  rw [integral_add hu (integrable_const _),
    integral_sub hg.integrable_sq (hi.const_mul _),integral_const_mul,
    integral_const,smul_eq_mul,ha] at hd
  have hh : (∫ x, g x ∂μ) = m*a := (div_mul_cancel₀ _ h.ne').symm
  rw [hh] at hd
  exact (le_div_iff₀ h).mpr (show m^2*a ≤ _ by linarith only [hd])

def pe (q m₀ m₁ : ℝ) :=
  ((1-q)*m₀*(-q/sqrt (q*(1-q))) + q*m₁*((1-q)/sqrt (q*(1-q))))^2

theorem pe_eq (hq : 0 < q) (hu : q < 1) (m₀ m₁ : ℝ) :
    pe q m₀ m₁ = q*(1-q)*(m₁-m₀)^2 := by
  have hp := mul_pos hq (sub_pos.mpr hu)
  rw [pe,← mul_div_assoc,← mul_div_assoc,← add_div,div_pow,Real.sq_sqrt hp.le]
  apply (div_eq_iff hp.ne').mpr
  ring

theorem pe_first (ha : μ.real Set.univ = a) (h : 0 < a) (hq : 0 < q) (hu : q < 1)
    (hδ : 0 < δ) {g f : Ω → ℝ} (hg : MemLp g 2 μ) (hf : MemLp f 2 μ) (m : ℝ) :
    q*(1-q)*((∫ x, g x ∂μ)/a-m)^2 ≤
      (1+δ)*(q*((∫ x, (g x-f x)^2 ∂μ)/a)) +
      (1+1/δ)*(q*(1-q)/a)*(∫ x, (f x-m)^2 ∂μ) := by
  have hq' := sub_pos.mpr hu
  have h₁ := conditional_sq ha h (hg.sub hf)
  have h₂ := conditional_sq ha h (hf.sub (memLp_const m))
  simp only [Pi.sub_apply] at h₁ h₂
  have hi := hf.integrable (by norm_num)
  rw [integral_sub (hg.integrable (by norm_num)) hi] at h₁
  rw [integral_sub hi (integrable_const _),integral_const,smul_eq_mul,ha] at h₂
  have he : (∫ x, g x ∂μ)/a-m =
      ((∫ x, g x ∂μ)-(∫ x, f x ∂μ))/a + ((∫ x, f x ∂μ)-a*m)/a := by
    field_simp
    <;> ring
  have h₃ := scaled_young hδ (((∫ x, g x ∂μ)-(∫ x, f x ∂μ))/a)
    (((∫ x, f x ∂μ)-a*m)/a)
  rw [he]
  refine (mul_le_mul_of_nonneg_left (h₃.trans (add_le_add
    (mul_le_mul_of_nonneg_left h₁ (by positivity))
    (mul_le_mul_of_nonneg_left h₂ (by positivity)))) (mul_pos hq hq').le).trans ?_
  have nn : 0 ≤ ∫ x, (g x-f x)^2 ∂μ := integral_nonneg fun _ => sq_nonneg _
  rw [mul_add]
  refine add_le_add ?_ (le_of_eq (by ring))
  refine (mul_le_mul_of_nonneg_right (show q*(1-q) ≤ q by nlinarith [sq_nonneg q])
    (by positivity : 0 ≤ (1+δ)*((∫ x, (g x-f x)^2 ∂μ)/a))).trans_eq ?_
  ring

theorem empty_mass [IsProbabilityMeasure ρ] (h : BranchLaw b l q ρ) :
    (Measure.pi fun _ : Fin b => ρ).real (emptyLayer b) = (1-q)^b := by
  have he : emptyLayer b = Set.univ.pi fun _ : Fin b => {s : Branch | s.1 = false} := by
    ext x; simp [emptyLayer,Set.mem_pi]
  have hv := h.vacantMass
  rw [bitPart,measureReal_def,Measure.map_apply measurable_snd MeasurableSet.univ,
    Set.preimage_univ,Measure.restrict_apply_univ] at hv
  rw [he,measureReal_def,Measure.pi_pi]
  simp [ENNReal.toReal_pow,hv]

theorem pe_last (hL : 1 ≤ L) (ha : 0 < a) (hq : 0 < q) (hu : q < 1) (hl : l ≤ 1.05)
    (he : q/a = l*(1-q)) {D E : ℝ} (hd : 0 ≤ D) (hE : 0 ≤ E) :
    let δ := 1/sqrt L
    (1+δ)*D + (1+1/δ)*(q/a)*(2/L)*((1-q)*E) ≤
      (1+5*δ)*(D+(1-q)*E) := by
  intro δ
  have hp : 0 < L := by linarith
  have hs : 1 ≤ sqrt L := Real.one_le_sqrt.mpr hL
  have hδ : 0 < δ := by unfold δ;positivity
  have h' : q/a ≤ 1.05 := by
    rw [he]
    nlinarith only [mul_le_mul_of_nonneg_right hl (sub_pos.mpr hu).le,hq]
  have ht : (1+1/δ)*(q/a)*(2/L) ≤ 5*δ := by
    refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h' (by positivity))
      (by positivity : 0 ≤ 2/L)).trans ?_
    unfold δ
    rw [one_div_one_div]
    have hs' := Real.sqrt_pos.mpr hp
    rw [← mul_div_assoc,← mul_div_assoc,div_le_div_iff₀ hp hs']
    nlinarith only [Real.sq_sqrt hp.le,hs,sq_nonneg (sqrt L-1)]
  rw [mul_add (1+5*δ)]
  have hn := mul_nonneg (sub_pos.mpr hu).le hE
  exact add_le_add (mul_le_mul_of_nonneg_right (by linarith) hd)
    (mul_le_mul_of_nonneg_right (by linarith only [ht]) hn)

def ProjectionChain (b : ℕ) (l q L : ℝ) : Prop :=
  ∀ ρ : Measure Branch, IsProbabilityMeasure ρ → BranchLaw b l q ρ →
    let ν := Measure.pi (fun _ : Fin b => ρ)
    let A := emptyLayer b
    let a := ν.real A
    let δ := 1/sqrt L
    ∀ f g : Forest b → ℝ, Measurable f → MemLp f 2 ν → MemLp g 2 (ν.restrict A) →
      forestEnergy b l ν f ≠ ∞ →
      let m := ∫ x, f x ∂ν
      let n := (∫ x in A, g x ∂ν)/a
      let D := q*((∫ x in A, (g x-f x)^2 ∂ν)/a)
      let E := (forestEnergy b l ν f).toReal
      let U := (1+δ)*D+(1+1/δ)*(q*(1-q)/a)*(∫ x in A, (f x-m)^2 ∂ν)
      let W := (1+δ)*D+(1+1/δ)*(q/a)*(2/L)*((1-q)*E)
      a = (1-q)^b ∧ q/a = l*(1-q) ∧
      pe q m n = q*(1-q)*(n-m)^2 ∧ q*(1-q)*(n-m)^2 ≤ U ∧
      U ≤ W ∧ W ≤ (1+5*δ)*(D+(1-q)*E)

theorem projection_of_product (hL : 1 ≤ L) (hl : l ≤ 1.05) (hq : 0 < q) (hu : q < 1)
    (he : q/(1-q) = l*(1-q)^b) (hc : ProductConclusion b l q (2/L)) :
    ProjectionChain b l q L := by
  intro ρ hρ hr ν A a δ f g hf hi hg hd m n D E U W
  letI : IsProbabilityMeasure ρ := hρ
  letI : IsProbabilityMeasure ν := by unfold ν;infer_instance
  have ha : a = (1-q)^b := empty_mass hr
  have hq' := sub_pos.mpr hu
  have hap : 0 < a := by rw [ha];exact pow_pos hq' b
  have hL' : 0 < L := by linarith
  have hδ : 0 < δ := by unfold δ;positivity
  have hratio : q/a = l*(1-q) := by
    apply (div_eq_iff hap.ne').mpr
    rw [ha,mul_right_comm]
    exact (div_eq_iff hq'.ne').mp he
  have hm : (ν.restrict A).real Set.univ = a := by
    rw [measureReal_def,Measure.restrict_apply_univ]
    rfl
  have hn : 0 ≤ D := by
    exact mul_nonneg hq.le (div_nonneg (integral_nonneg fun _ => sq_nonneg _) hap.le)
  refine ⟨ha,hratio,pe_eq hq hu m n,pe_first hm hap hq hu hδ hg (hi.restrict _) m,?_,
    pe_last hL hap hq hu hl hratio hn ENNReal.toReal_nonneg⟩
  have hz : (∫ x, f x-m ∂ν) = 0 := by
    rw [integral_sub (hi.integrable (by norm_num)) (integrable_const m),integral_const]
    simp [ν,m]
  have ht := hc.2 ρ hρ hr (fun x => f x-m) (hf.sub measurable_const)
    (hi.sub (memLp_const m)) hz
  have heq : forestEnergy b l ν (fun x => f x-m) = forestEnergy b l ν f := by
    simp only [forestEnergy,sub_sub_sub_cancel_right]
  change _ ≤ _ * forestEnergy b l ν (fun x => f x-m) at ht
  rw [heq] at ht
  have hh : (∫ x in A, (f x-m)^2 ∂ν) ≤ (2/L)*E :=
    moment_le_cost hd (by positivity) (hf.sub measurable_const) ht
  unfold U W
  refine add_le_add le_rfl ?_
  refine (mul_le_mul_of_nonneg_left hh
    (show 0 ≤ (1+1/δ)*(q*(1-q)/a) from by positivity)).trans_eq ?_
  ring

open Band

theorem projection_chain :
    ∀ᶠ b : ℕ in atTop, ∀ l : ℝ, 0 < l → l ≤ 1.05 → 1/(log (b+1))^2 ≤ l →
      ∀ {V : Type} (T : SimpleGraph V) (μ : Measure (V → Bool)) [IsProbabilityMeasure μ],
      T.IsTree → (∀ v, (T.neighborSet v).ncard = b+1) → TreeMarkovLaw T (b+1) μ l →
      ∃ q : ℝ, 0 < q ∧ q < 1 ∧ q/(1-q) = l*(1-q)^b ∧
        (∃ ρ : Measure Branch, IsProbabilityMeasure ρ ∧ BranchLaw b l q ρ) ∧
        ProjectionChain b l q (log (b+1)) := by
  obtain ⟨B,hB⟩ := lemma131_spin_semantic_proved 1 one_pos
  obtain ⟨k,hk⟩ := exists_nat_gt (exp 1)
  filter_upwards [eventually_ge_atTop B,eventually_ge_atTop k] with b hb hb'
  intro l hl hu hw V T μ _ ht hreg hm
  obtain ⟨N,hN⟩ := regular_tree_ports (Nat.succ_pos b) hreg
  have hg := markov_gibbs (Nat.succ_pos b) hN ht hl hm
  obtain ⟨q,hq,hq',he,_,hc⟩ := hB b hb l hl hu T μ ht hreg hg hm
  have hc' : ProductConclusion b l q (2/log (b+1)) := by simpa only [one_add_one_eq_two] using hc hw
  have hL : 1 ≤ log (b+1) := (le_log_iff_exp_le (by positivity : (0:ℝ)<b+1)).mpr
    (hk.le.trans ((Nat.cast_le.mpr hb').trans (by linarith)))
  exact ⟨q,hq,hq',he,hc'.1,projection_of_product hL hu hq hq' he hc'⟩
end
end Transition.Table.Env
#print axioms Transition.Table.Env.projection_chain