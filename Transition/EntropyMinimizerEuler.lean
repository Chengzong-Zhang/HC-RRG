import Transition.EntropyMinimum
import Transition.RelaxedCarry

namespace Transition
open P8Hardcore Real Finset
noncomputable section
open Classical
set_option maxHeartbeats 2000000

private theorem entropySq_eq_phiEnt {n : ℕ} (G : Graph n) (z : ℝ) (f : State G → ℝ) :
    entropySq G z f = phiEnt (law G z) (fun X => (f X)^2) := rfl

theorem phiEnt_scale {S : Type} [Fintype S] (μ f : S → ℝ) {c : ℝ} (hc : 0 < c) :
    phiEnt μ (fun X => c*f X) = c*phiEnt μ f := by
  have hs (x : ℝ) : (c*x)*log (c*x) = c*(x*log x) + c*log c*x := by
    by_cases hx : x = 0
    · simp [hx]
    · rw [Real.log_mul hc.ne' hx]
      ring
  have hm : mean μ (fun X => c*f X) = c*mean μ f := by
    unfold mean
    rw [mul_sum]
    exact sum_congr rfl fun X _ => by ring
  unfold phiEnt
  rw [hm, hs]
  have hsum : mean μ (fun X => (c*f X)*log (c*f X)) =
      c*mean μ (fun X => f X*log (f X)) + c*log c*mean μ f := by
    unfold mean
    simp only [hs, mul_sum, ← sum_add_distrib]
    exact sum_congr rfl fun X _ => by ring
  rw [hsum]
  ring

private theorem birthEnergy_absolute {n : ℕ} (G : Graph n) {z : ℝ} (hz : 0 < z)
    (f : State G → ℝ) :
    birthEnergy G (fun _ => z) (fun X => |f X|) ≤ birthEnergy G (fun _ => z) f := by
  unfold birthEnergy
  refine sum_le_sum fun X _ => mul_le_mul_of_nonneg_left
    (sum_le_sum fun i _ => ?_) (hardCore_pos G _ (fun _ => hz) X).le
  by_cases hi : Available G X i
  · simp only [dif_pos hi]
    apply mul_le_mul_of_nonneg_left _ hz.le
    have h := pow_le_pow_left₀ (abs_nonneg (|f (insertState G X i hi)| - |f X|))
      (abs_abs_sub_abs_le_abs_sub (f (insertState G X i hi)) (f X)) 2
    simpa only [sq_abs] using h
  · simp only [dif_neg hi,le_refl]

private theorem extend_normalized_minimum {S : Type} [Fintype S]
    {μ : S → ℝ} (hμ : ∀ X, 0 < μ X) (D : (S → ℝ) → ℝ)
    (hD₀ : ∀ f, 0 ≤ D f) (habs : ∀ f, D (fun X => |f X|) ≤ D f)
    (hscale : ∀ c : ℝ, ∀ f, D (fun X => c*f X) = c^2*D f)
    {α : ℝ} (hα : 0 ≤ α)
    (hmin : ∀ h : S → ℝ, (∀ X, 0 ≤ h X) → normSq μ h = 1 →
      0 < phiEnt μ (fun X => (h X)^2) → α ≤ D h / phiEnt μ (fun X => (h X)^2)) :
    ∀ h, α*phiEnt μ (fun X => (h X)^2) ≤ D h := by
  intro h
  let E (g : S → ℝ) := phiEnt μ (fun X => (g X)^2)
  change α*E h ≤ D h
  by_cases hh : 0 < E h
  swap
  · exact (mul_nonpos_of_nonneg_of_nonpos hα (le_of_not_gt hh)).trans (hD₀ h)
  have hn : 0 < normSq μ h := by
    by_contra hnot
    have hzero (X : S) : h X = 0 := by
      by_contra hne
      exact hnot ((mul_pos (hμ X) (sq_pos_of_ne_zero hne)).trans_le
        (single_le_sum (f := fun Y => μ Y*(h Y)^2)
          (fun Y _ => mul_nonneg (hμ Y).le (sq_nonneg _)) (mem_univ X)))
    simp [E,phiEnt,mean,hzero] at hh
  let c := (sqrt (normSq μ h))⁻¹
  have hc : 0 < c := inv_pos.mpr (sqrt_pos.mpr hn)
  let H := fun X => c*|h X|
  have hH : normSq μ H = 1 := by
    have heq : normSq μ H = c^2 * normSq μ h := by
      unfold normSq mean H
      simp only [mul_pow,sq_abs,mul_sum]
      exact sum_congr rfl fun X _ => by ring
    rw [heq]
    dsimp only [c]
    rw [inv_pow,sq_sqrt hn.le,inv_mul_cancel₀ hn.ne']
  have hE : E H = c^2*E h := by
    change phiEnt μ (fun X => (c*|h X|)^2) = c^2*phiEnt μ (fun X => (h X)^2)
    simp only [mul_pow,sq_abs]
    exact phiEnt_scale μ _ (sq_pos_of_pos hc)
  have hd : D H ≤ c^2*D h := (hscale c _).trans_le
    (mul_le_mul_of_nonneg_left (habs h) (sq_nonneg _))
  have hEpos : 0 < E H := by rw [hE]; exact mul_pos (sq_pos_of_pos hc) hh
  have hbound : α*E H ≤ D H := (le_div_iff₀ hEpos).mp
    (hmin H (fun X => mul_nonneg hc.le (abs_nonneg _)) hH hEpos)
  rw [hE,mul_left_comm] at hbound
  exact le_of_mul_le_mul_left (hbound.trans hd) (sq_pos_of_pos hc)

private theorem entropySq_fun_eq {n : ℕ} (G : Graph n) (z : ℝ) :
    entropySq G z = fun f => phiEnt (law G z) (fun X => (f X)^2) :=
  funext (entropySq_eq_phiEnt G z)

private theorem normalized_attained_of_entropy_eq {S : Type} [Fintype S] {μ : S → ℝ}
    (hμ : IsProbability μ) (hpos : ∀ X, 0 < μ X) (D E : (S → ℝ) → ℝ)
    (hE : E = fun f => phiEnt μ (fun X => (f X)^2))
    (hD : Continuous D) {γ a : ℝ} (hγ : 0 < γ) (ha : 0 ≤ a) (haγ : 16*a < γ)
    (hgap : ∀ f, γ*variance μ f ≤ D f)
    (g : S → ℝ) (hg : ∀ X, 0 ≤ g X) (hgn : normSq μ g = 1)
    (hge : 0 < E g) (hga : D g ≤ a * E g) :
    ∃ f : S → ℝ, (∀ X, 0 ≤ f X) ∧ normSq μ f = 1 ∧ 0 < E f ∧
      ∀ h : S → ℝ, (∀ X, 0 ≤ h X) → normSq μ h = 1 → 0 < E h →
        D f / E f ≤ D h / E h := by
  subst E
  exact entropy_normalized_attained hμ hpos D hD hγ ha haγ hgap g hg hgn hge hga

private theorem hardcore_normalized_attained {n : ℕ} [Nonempty (Fin n)] (G : Graph n)
    {z γ a : ℝ} (hz : 0 < z) (hγ : 0 < γ) (ha : 0 ≤ a) (haγ : 16*a < γ)
    (hgap : ∀ f, γ*variance (law G z) f ≤ birthEnergy G (fun _ => z) f)
    (g : State G → ℝ) (hg : ∀ X, 0 ≤ g X) (hgn : normSq (law G z) g = 1)
    (hge : 0 < entropySq G z g) (hga : birthEnergy G (fun _ => z) g ≤ a*entropySq G z g) :
    ∃ f : State G → ℝ, (∀ X, 0 ≤ f X) ∧ normSq (law G z) f = 1 ∧ 0 < entropySq G z f ∧
      ∀ h : State G → ℝ, (∀ X, 0 ≤ h X) → normSq (law G z) h = 1 → 0 < entropySq G z h →
        birthEnergy G (fun _ => z) f / entropySq G z f ≤
          birthEnergy G (fun _ => z) h / entropySq G z h := by
  have hN : 0 < n := Nat.pos_of_ne_zero (fun hn => by
    obtain ⟨i⟩ := ‹Nonempty (Fin n)›
    subst n
    exact Fin.elim0 i)
  letI : NeZero n := ⟨hN.ne'⟩
  exact normalized_attained_of_entropy_eq (Relaxed.probability_law G hz)
    (hardCore_pos G _ (fun _ => hz)) (birthEnergy G (fun _ => z)) (entropySq G z)
    (entropySq_fun_eq G z) (continuous_birth_fixed G (fun _ => z))
    hγ ha haγ hgap g hg hgn hge hga

/-- The finite hard-core entropy quotient attains its minimum below the
scalar gap neighborhood. The resulting minimizer solves the unconstrained
Euler equation at every state of the chain. -/
theorem entropy_minimizer_of_trial {n : ℕ} [Nonempty (Fin n)] (G : Graph n)
    {z γ a : ℝ} (hz : 0 < z) (hγ : 0 < γ) (ha : 0 ≤ a) (haγ : 16*a < γ)
    (hgap : ∀ f, γ*variance (law G z) f ≤ birthEnergy G (fun _ => z) f)
    (g : State G → ℝ) (hg : ∀ X, 0 ≤ g X) (hgn : normSq (law G z) g = 1)
    (hge : 0 < entropySq G z g) (hga : birthEnergy G (fun _ => z) g ≤ a*entropySq G z g) :
    ∃ f : State G → ℝ, normSq (law G z) f = 1 ∧ 0 < entropySq G z f ∧
      let α := birthEnergy G (fun _ => z) f / entropySq G z f
      α ≤ a ∧ (∀ h, α*entropySq G z h ≤ birthEnergy G (fun _ => z) h) ∧
      ∀ X, 0 < f X ∧ negativeGenerator G (fun _ => z) f X / f X = α*log (f X^2) := by
  let μ := law G z
  let D := birthEnergy G (fun _ => z)
  let E := entropySq G z
  have hμ₀ : ∀ X, 0 < μ X := hardCore_pos G (fun _ => z) (fun _ => hz)
  obtain ⟨f,hf,hfn,hfe,hmin⟩ := hardcore_normalized_attained G hz hγ ha haγ hgap g hg hgn hge hga
  change 0 < E f at hfe
  let α := D f / E f
  have hα : 0 ≤ α := div_nonneg (birthEnergy_nonneg G _ (fun _ => hz) f) hfe.le
  have hle : α ≤ a := (hmin g hg hgn hge).trans ((div_le_iff₀ hge).mpr hga)
  have hscale (c : ℝ) (h : State G → ℝ) : D (fun X => c*h X) = c^2*D h := by
    simpa only [sub_zero] using affine_birth G (fun _ => z) h 0 c
  have hmin' := hmin
  simp only [entropySq_eq_phiEnt] at hmin'
  have hb : ∀ h, α*E h ≤ D h := by
    dsimp only [E]
    simp only [entropySq_eq_phiEnt]
    exact extend_normalized_minimum (μ := μ) hμ₀ D
      (birthEnergy_nonneg G _ (fun _ => hz)) (birthEnergy_absolute G hz) hscale hα hmin'
  have hzero : D f - α*E f = 0 := by
    dsimp [α]
    rw [div_mul_cancel₀ _ hfe.ne',sub_self]
  have hstat (h : State G → ℝ) : D f - α*E f ≤ D h - α*E h := by
    rw [hzero]
    exact sub_nonneg.mpr (hb h)
  have heuler : ∀ X, 0 < f X ∧ negativeGenerator G (fun _ => z) f X / f X = α * log (f X^2) :=
    normalized_entropy_minimizer_euler G hz f hfn hf hstat
  exact ⟨f,hfn,hfe,hle,hb,heuler⟩

/-- Failure of a proposed entropy bound produces the normalized positive
Euler minimizer, once the scalar gap separates the trial quotient from constants. -/
theorem entropy_minimizer_of_failed_bound {n : ℕ} [Nonempty (Fin n)] (G : Graph n)
    {z γ a : ℝ} (hz : 0 < z) (hγ : 0 < γ) (ha : 0 ≤ a) (haγ : 16*a < γ)
    (hgap : ∀ f, γ*variance (law G z) f ≤ birthEnergy G (fun _ => z) f)
    (hfail : ∃ g : State G → ℝ, birthEnergy G (fun _ => z) g < a*entropySq G z g) :
    ∃ f : State G → ℝ, normSq (law G z) f = 1 ∧ 0 < entropySq G z f ∧
      let α := birthEnergy G (fun _ => z) f / entropySq G z f
      α ≤ a ∧ (∀ h, α*entropySq G z h ≤ birthEnergy G (fun _ => z) h) ∧
      ∀ X, 0 < f X ∧ negativeGenerator G (fun _ => z) f X / f X = α*log (f X^2) := by
  let μ := law G z
  let D := birthEnergy G (fun _ => z)
  have hμ : ∀ X, 0 < μ X := hardCore_pos G (fun _ : Fin n => z) (fun _ => hz)
  have hscale (c : ℝ) (h : State G → ℝ) : D (fun X => c*h X) = c^2*D h := by
    simpa only [sub_zero] using affine_birth G (fun _ => z) h 0 c
  have htrial : ∃ g : State G → ℝ, (∀ X, 0 ≤ g X) ∧ normSq μ g = 1 ∧
      0 < entropySq G z g ∧ D g < a*entropySq G z g := by
    by_contra! hnone
    have hmin (g : State G → ℝ) (hg : ∀ X, 0 ≤ g X) (hgn : normSq μ g = 1)
        (he : 0 < phiEnt μ (fun X => (g X)^2)) : a ≤ D g / phiEnt μ (fun X => (g X)^2) := by
      apply (le_div_iff₀ he).mpr
      rw [← entropySq_eq_phiEnt G z g]
      exact hnone g hg hgn ((entropySq_eq_phiEnt G z g).symm ▸ he)
    have hb := extend_normalized_minimum hμ D (birthEnergy_nonneg G _ (fun _ => hz))
      (birthEnergy_absolute G hz) hscale ha hmin
    obtain ⟨g,hg⟩ := hfail
    rw [entropySq_eq_phiEnt G z g] at hg
    exact (not_lt_of_ge (hb g)) hg
  obtain ⟨g,hg,hn,he,ht⟩ := htrial
  exact entropy_minimizer_of_trial G hz hγ ha haγ hgap g hg hn he ht.le

end
end Transition

#print axioms Transition.entropy_minimizer_of_trial

#print axioms Transition.entropy_minimizer_of_failed_bound
