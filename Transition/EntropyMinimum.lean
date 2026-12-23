import Transition.EntropyEuler
import Transition.SmallActivityAtom
import Transition.RayleighCompact

namespace Transition
open P8Hardcore Real Finset
noncomputable section
open Classical

/-- The elementary neighborhood bound needed to keep the entropy quotient
away from zero around a normalized constant. -/
theorem normalized_entropy_le_variance {S : Type} [Fintype S] {μ : S → ℝ}
    (hμ : IsProbability μ) (f : S → ℝ) (hn : normSq μ f = 1)
    (hf : ∀ x, 0 ≤ f x ∧ f x ≤ 2) :
    phiEnt μ (fun x => (f x)^2) ≤ 16 * variance μ f := by
  have hs := Local.entropy_chi hμ (f := fun x => (f x)^2) (fun _ => sq_nonneg _)
    (show 0 < normSq μ f by rw [hn]; norm_num)
  change normSq μ f * phiEnt μ (fun x => (f x)^2) ≤ variance μ (fun x => (f x)^2) at hs
  rw [hn,one_mul] at hs
  let a := mean μ f
  have ha : a ∈ Set.Icc (0:ℝ) 2 := by
    unfold a mean
    refine ⟨sum_nonneg fun x _ => mul_nonneg (hμ.1 x) (hf x).1,?_⟩
    calc
      _ ≤ ∑ x, μ x*2 := sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (hf x).2 (hμ.1 x)
      _ = _ := by rw [← sum_mul,hμ.2,one_mul]
  refine hs.trans ((Small.variance_compare hμ _ (a^2)).trans ?_)
  unfold variance mean
  rw [mul_sum]
  refine sum_le_sum fun x _ => ?_
  have hsum : (f x+a)^2 ≤ 16 := by
    have hle : f x + a ≤ 4 := by linarith only [(hf x).2,ha.2]
    exact (pow_le_pow_left₀ (add_nonneg (hf x).1 ha.1) hle 2).trans_eq (by norm_num)
  calc
    _ = (f x+a)^2 * (μ x * (f x-a)^2) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hsum (mul_nonneg (hμ.1 x) (sq_nonneg _))

theorem continuous_phiEnt_fixed {S : Type} [Fintype S] (μ : S → ℝ) :
    Continuous (fun f : S → ℝ => phiEnt μ (fun x => (f x)^2)) := by
  have hnorm : Continuous (normSq μ) := by
    unfold normSq mean
    fun_prop
  unfold phiEnt
  exact (continuous_finset_sum _ fun x _ => continuous_const.mul
    (Real.continuous_mul_log.comp ((continuous_apply x).pow 2))).sub
    (Real.continuous_mul_log.comp hnorm)

/-- Attainment among nonnegative normalized functions whenever a trial
quotient lies below the neighborhood bound supplied by the scalar gap. -/
theorem entropy_normalized_attained {S : Type} [Fintype S] {μ : S → ℝ}
    (hμ : IsProbability μ) (hpos : ∀ X, 0 < μ X)
    (D : (S → ℝ) → ℝ) (hD : Continuous D) {γ a : ℝ} (hγ : 0 < γ)
    (ha : 0 ≤ a) (haγ : 16*a < γ) (hgap : ∀ f, γ*variance μ f ≤ D f)
    (g : S → ℝ) (hg : ∀ X, 0 ≤ g X) (hgn : normSq μ g = 1)
    (hge : 0 < phiEnt μ (fun X => (g X)^2))
    (hga : D g ≤ a * phiEnt μ (fun X => (g X)^2)) :
    ∃ f : S → ℝ, (∀ X, 0 ≤ f X) ∧ normSq μ f = 1 ∧
      0 < phiEnt μ (fun X => (f X)^2) ∧
      ∀ h : S → ℝ, (∀ X, 0 ≤ h X) → normSq μ h = 1 →
        0 < phiEnt μ (fun X => (h X)^2) →
        D f / phiEnt μ (fun X => (f X)^2) ≤ D h / phiEnt μ (fun X => (h X)^2) := by
  let Ent (f : S → ℝ) := phiEnt μ (fun X => (f X)^2)
  let Box : Set (S → ℝ) := {f | ∀ X, f X ∈ Set.Icc 0 (sqrt (1/μ X))}
  let Upper : Set (S → ℝ) := {f | ∃ X, 2 ≤ f X}
  let A := Box ∩ (Upper ∩ ({f | normSq μ f = 1} ∩ {f | D f ≤ a*Ent f}))
  have hEnt : Continuous Ent := continuous_phiEnt_fixed μ
  have hnorm : Continuous (normSq μ) := by
    unfold normSq mean
    fun_prop
  have hUpper : IsClosed Upper := by
    have he : Upper = ⋃ X : S, {f : S → ℝ | 2 ≤ f X} := by
      ext f
      simp [Upper]
    rw [he]
    exact isClosed_iUnion_of_finite (fun X => isClosed_le continuous_const (continuous_apply X))
  have hcompact : IsCompact A := (isCompact_pi_infinite fun X => isCompact_Icc).inter_right
    (hUpper.inter ((isClosed_eq hnorm continuous_const).inter
      (isClosed_le hD (continuous_const.mul hEnt))))
  have hbox (f : S → ℝ) (hf : ∀ X, 0 ≤ f X) (hn : normSq μ f = 1) : f ∈ Box := by
    intro X
    refine ⟨hf X, (le_sqrt (hf X) (div_nonneg zero_le_one (hpos X).le)).mpr ?_⟩
    apply (le_div_iff₀ (hpos X)).mpr
    rw [mul_comm]
    exact (single_le_sum (f := fun Y => μ Y*(f Y)^2)
      (fun Y _ => mul_nonneg (hμ.1 Y) (sq_nonneg _)) (mem_univ X)).trans_eq hn
  have hvar (f : S → ℝ) (hv : 0 < Ent f) : 0 < variance μ f := by
    apply Classical.byContradiction
    intro h
    have hconstant (X : S) : f X = mean μ f := by
      have hterm : μ X*(f X-mean μ f)^2 ≤ 0 :=
        (single_le_sum (f := fun Y => μ Y*(f Y-mean μ f)^2)
          (fun Y _ => mul_nonneg (hμ.1 Y) (sq_nonneg _)) (mem_univ X)).trans (le_of_not_gt h)
      exact sub_eq_zero.mp (sq_eq_zero_iff.mp
        (le_antisymm (nonpos_of_mul_nonpos_right hterm (hpos X)) (sq_nonneg _)))
    have he : f = fun _ => mean μ f := funext hconstant
    rw [he] at hv
    simpa [Ent, phiEnt, mean, ← sum_mul, hμ.2] using hv
  have hmem (f : S → ℝ) (hf : ∀ X, 0 ≤ f X) (hn : normSq μ f = 1)
      (hEntpos : 0 < Ent f) (hbelow : D f ≤ a*Ent f) : f ∈ A := by
    refine ⟨hbox f hf hn,?_,hn,hbelow⟩
    apply Classical.byContradiction
    intro hb
    have hlt (X : S) : f X < 2 := lt_of_not_ge (fun h => hb ⟨X,h⟩)
    have hloc := normalized_entropy_le_variance hμ f hn (fun X => ⟨hf X,(hlt X).le⟩)
    have hstrict := mul_lt_mul_of_pos_right haγ (hvar f hEntpos)
    have hle := mul_le_mul_of_nonneg_left hloc ha
    linarith only [hgap f,hbelow,hle,hstrict]
  have hA (f : S → ℝ) (hf : f ∈ A) : 0 < Ent f := by
    obtain ⟨hb, ⟨X,hX⟩, hn, hd⟩ := hf
    change normSq μ f = 1 at hn
    have hne : ∃ Y, f Y ≠ f X := by
      apply Classical.byContradiction
      intro h
      have he : f = fun _ => f X := funext (fun Y => Classical.byContradiction (fun hy => h ⟨Y,hy⟩))
      have hnorm : (f X)^2 = 1 := by
        conv_lhs at hn => rw [he]
        simpa [normSq,mean,← sum_mul,hμ.2] using hn
      have hx2 := pow_le_pow_left₀ (by norm_num : 0 ≤ (2:ℝ)) hX 2
      norm_num [hnorm] at hx2
    obtain ⟨Y,hY⟩ := hne
    have hDpos := (mul_pos hγ (variance_pos_of_ne hpos _ hY)).trans_le (hgap f)
    exact pos_of_mul_pos_right (hDpos.trans_le hd) ha
  obtain ⟨f,hf,hmin⟩ := hcompact.exists_isMinOn ⟨g,hmem g hg hgn hge hga⟩
    (hD.continuousOn.div hEnt.continuousOn (fun f hf => (hA f hf).ne'))
  refine ⟨f,fun X => (hf.1 X).1,hf.2.2.1,hA f hf,?_⟩
  intro h hh hhn hhe
  by_cases h' : D h ≤ a*Ent h
  · exact hmin (hmem h hh hhn hhe h')
  · exact ((div_le_iff₀ (hA f hf)).mpr hf.2.2.2).trans
      ((le_div_iff₀ hhe).mpr (le_of_not_ge h'))

end
end Transition

#print axioms Transition.entropy_normalized_attained
