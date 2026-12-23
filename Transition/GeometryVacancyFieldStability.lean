import Transition.GeometryVacancyFieldPerturbedVariance
import Transition.GeometryVacancyFieldProfile
namespace Transition.Field
noncomputable section
open Real P8Hardcore Finset Classical Filter Vacancy
variable {C l β : ℝ} {n d : ℕ} {G : Graph n} {H : Finset (Fin n)} {p : Fin n → ℝ}

open scoped Topology

def Stable (d n : ℕ) (G : Graph n) :=
  let β := jointSmall 1000/10000
  ∀ l : ℝ, ∀ p : Fin n → ℝ, LocalData G l p → ∀ q : ℝ, Reference d l q →
  ∀ H : Finset (Fin n), (∀ i ∈ H, power d (-β)/2 ≤ p i) →
    (∀ i ∉ H, p i ≤ power d (-β)) →
    (H.card:ℝ) ≤ 2*(y d β*N n d) → (d:ℝ)/n*totalMismatch G l p ≤ 1 →
    (H.card:ℝ) ≤ 2*totalMismatch G l p ∧
    ∑ i, (p i-q)^2 ≤ 200*L d*totalMismatch G l p

theorem stable_whp : ∀ᶠ d : ℕ in atTop, WithHighProbabilityDegree d (Stable d) := by
  let β := jointSmall 1000/10000
  obtain ⟨hβ,hβ',_⟩ := exponents (by norm_num : (1:ℝ) ≤ 1000)
  filter_upwards [critical_cuts_whp,unique_expansion_whp (show 0 < β/100 from
    div_pos hβ (by norm_num)),wide_eventually hβ hβ',
    (solo_rate hβ).eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 0.1)),
    (solo_loss_limit hβ).eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 0.1))]
    with d h₁ h₂ w he hl
  intro ε hε
  obtain ⟨m,hm⟩ := joint_event h₁ h₂ ε hε
  refine ⟨m,fun n hn hn' hd => (hm n hn hn' hd).trans ?_⟩
  unfold uniformProb
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  apply Nat.cast_le.mpr
  refine card_le_card (fun G hG => ?_)
  simp only [mem_filter,mem_univ,true_and] at hG ⊢
  obtain ⟨hc,hx⟩ := hG
  intro l p e q hq H hin hout hH herr
  have a : Perturbed d β G.val l p H q := ⟨w,w.hd.trans hd,G.property,e,hq,hin,hout⟩
  have ht := hc _ (Or.inr (Or.inl rfl))
  have hg := hc _ (Or.inr (Or.inr rfl))
  exact ⟨a.small_bound herr ht hg hx hH he.le hl.le,
    a.variance_control herr ht hg hx hH he.le hl.le⟩

/-- A diagonal finite sequence only needs vanishing average BP error.
No exactness condition on any member of the sequence is needed. -/
theorem stable_limit {n : ℕ → ℕ} {G : ∀ k, Graph (n k)}
    {p : ∀ k, Fin (n k) → ℝ} {H : ∀ k, Finset (Fin (n k))} {q : ℝ}
    (hG : ∀ᶠ k in atTop, Stable d (n k) (G k))
    (he : ∀ᶠ k in atTop, LocalData (G k) l (p k)) (hq : Reference d l q)
    (hH : ∀ᶠ k in atTop, (∀ i ∈ H k, power d (-(jointSmall 1000/10000))/2 ≤ p k i) ∧
      (∀ i ∉ H k, p k i ≤ power d (-(jointSmall 1000/10000))) ∧
      ((H k).card:ℝ) ≤ 2*(y d (jointSmall 1000/10000)*N (n k) d))
    (hlim : Tendsto (fun k => totalMismatch (G k) l (p k)/n k) atTop (𝓝 0)) :
    Tendsto (fun k => ((H k).card:ℝ)/n k) atTop (𝓝 0) ∧
    Tendsto (fun k => (∑ i, (p k i-q)^2)/(n k:ℝ)) atTop (𝓝 0) := by
  have ht := hlim.const_mul (d:ℝ)
  rw [mul_zero] at ht
  have h := ht.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1))
  have hb : ∀ᶠ k in atTop, ((H k).card:ℝ) ≤ 2*totalMismatch (G k) l (p k) ∧
      ∑ i, (p k i-q)^2 ≤ 200*L d*totalMismatch (G k) l (p k) := by
    filter_upwards [hG,he,hH,h] with k hg ha hU hm
    exact hg _ _ ha _ hq _ hU.1 hU.2.1 hU.2.2 (by rw [div_mul_eq_mul_div,mul_div_assoc]; exact hm.le)
  constructor
  · have h₂ := hlim.const_mul (2:ℝ)
    rw [mul_zero] at h₂
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h₂
    · exact Eventually.of_forall fun _ => by positivity
    filter_upwards [hb] with k h
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right h.1 (Nat.cast_nonneg _)
  · have h₂ := hlim.const_mul (200*L d)
    rw [mul_zero] at h₂
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h₂
    · exact Eventually.of_forall fun _ => by positivity
    filter_upwards [hb] with k h
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right h.2 (Nat.cast_nonneg _)
end
end Transition.Field
#print axioms Transition.Field.stable_whp
#print axioms Transition.Field.stable_limit
