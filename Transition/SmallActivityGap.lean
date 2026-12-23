import Transition.SmallActivityBridge
/- Weighted eigenfunction criterion adapted from P8Hardcore.KernelSpectrum and SparseSpectral. -/
import Mathlib.Analysis.InnerProductSpace.Spectrum

namespace Transition.Small
open P8Hardcore
noncomputable section
open Classical
open scoped InnerProductSpace

def markovCoordinates {S : Type*} [Fintype S] (μ : S → ℝ) (hμ : ∀ x, 0 < μ x) :
    (S → ℝ) ≃ₗ[ℝ] EuclideanSpace ℝ S where
  toFun f := (WithLp.equiv 2 _).symm (fun x => Real.sqrt (μ x) * f x)
  invFun z x := z x / Real.sqrt (μ x)
  left_inv f := by
    funext x
    change Real.sqrt (μ x) * f x / Real.sqrt (μ x) = f x
    rw [mul_comm, mul_div_cancel_right₀ _ (Real.sqrt_pos_of_pos (hμ x)).ne']
  right_inv z := by
    ext x
    change Real.sqrt (μ x) * (z x / Real.sqrt (μ x)) = z x
    rw [← mul_div_assoc, mul_comm (Real.sqrt (μ x)), mul_div_cancel_right₀ _ (Real.sqrt_pos_of_pos (hμ x)).ne']
  map_add' f g := by
    ext x
    exact mul_add _ _ _
  map_smul' r f := by
    ext x
    exact mul_left_comm _ _ _

theorem markov_inner {S : Type*} [Fintype S] (μ : S → ℝ) (hμ : ∀ x, 0 < μ x)
    (f g : S → ℝ) :
    ⟪markovCoordinates μ hμ f, markovCoordinates μ hμ g⟫_ℝ =
      mean μ (fun x => f x * g x) := by
  rw [PiLp.inner_apply]
  apply Finset.sum_congr rfl
  intro x _
  rw [RCLike.inner_apply]
  change (Real.sqrt (μ x) * g x) * (Real.sqrt (μ x) * f x) = μ x * (f x * g x)
  calc
    _ = Real.sqrt (μ x)^2 * (f x * g x) := by ring
    _ = _ := by rw [Real.sq_sqrt (hμ x).le]


variable {S : Type*} [Fintype S]
def markovLaplacian (P : S → S → ℝ) : (S → ℝ) →ₗ[ℝ] (S → ℝ) where
  toFun f x := f x - step P f x
  map_add' f g := by
    funext x
    change (f x + g x) - (∑ y, P x y * (f y + g y)) =
      (f x - step P f x) + (g x - step P g x)
    simp only [step, mul_add, Finset.sum_add_distrib]
    ring
  map_smul' a f := by
    funext x
    change a * f x - (∑ y, P x y * (a * f y)) =
      a * (f x - step P f x)
    simp only [step, mul_left_comm (P x _), ← Finset.mul_sum, mul_sub]

private theorem markov_step_center (P : S → S → ℝ) (hP : IsKernel P) (f : S → ℝ) (a : ℝ) (x : S) :
    step P (fun y => f y - a) x = step P f x - a := by
  simp only [step, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hP.2, one_mul]


variable {μ : S → ℝ} {P : S → S → ℝ} {b : ℝ}

set_option maxHeartbeats 1200000 in
/-- The full-support reversible spectral criterion does not assume irreducibility.
Nonconstant fixed points count as eigenfunctions with Laplacian eigenvalue zero. -/
theorem gapAtLeast_of_reversible_eigen
    (hμ : IsProbability μ) (hpos : ∀ x, 0 < μ x) (hP : IsKernel P) (hrev : IsReversible μ P)
    (heig : ∀ (a : ℝ) (g : S → ℝ), (∀ x, step P g x = (1 - a) * g x) →
      (∃ x y, g x ≠ g y) → b ≤ a) : ∀ f, b * variance μ f ≤ dirichlet μ P f := by
  let W := markovCoordinates μ hpos
  have hinnerW := markov_inner μ hpos
  let A := W.toLinearMap.comp ((markovLaplacian P).comp W.symm.toLinearMap)
  have hAW (f : S → ℝ) : A (W f) = W (fun x => f x - step P f x) := by
    change W (markovLaplacian P (W.symm (W f))) = _
    rw [W.symm_apply_apply]
    rfl
  have hA : A.IsSymmetric := by
    intro x y
    obtain ⟨f, rfl⟩ := W.surjective x
    obtain ⟨g, rfl⟩ := W.surjective y
    rw [hAW, hAW]
    rw [hinnerW, hinnerW]
    simp only [mean, mul_sub, sub_mul, Finset.sum_sub_distrib]
    have h := inner_step_swap hrev f g
    unfold mean at h
    rw [h]
  have hgEig (g : S → ℝ) (a : ℝ) (he : A (W g) = a • W g) :
      ∀ x, step P g x = (1 - a) * g x := by
    rw [hAW, ← map_smul] at he
    intro x
    have hg := congrFun (W.injective he) x
    change g x - step P g x = a * g x at hg
    linarith only [hg]
  intro f
  let m := mean μ f
  let F (x : S) := f x - m
  have hcenter : mean μ F = 0 := by
    simp only [mean, F, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hμ.2, one_mul]
    exact sub_self m
  let basis := hA.eigenvectorBasis (rfl : Module.finrank ℝ (EuclideanSpace ℝ S) = _)
  let eigenvalues := hA.eigenvalues (rfl : Module.finrank ℝ (EuclideanSpace ℝ S) = _)
  have hq : b * ⟪W F, W F⟫_ℝ ≤ ⟪W F, A (W F)⟫_ℝ := by
    rw [← basis.sum_inner_mul_inner (W F) (W F), ← basis.sum_inner_mul_inner (W F) (A (W F)), Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    have he : A (basis i) = eigenvalues i • basis i := hA.apply_eigenvectorBasis rfl i
    have hh : ⟪basis i, A (W F)⟫_ℝ = eigenvalues i * ⟪basis i, W F⟫_ℝ := by
      rw [← hA, he, real_inner_smul_left]
    simp only [hh, show ⟪W F, basis i⟫_ℝ = ⟪basis i, W F⟫_ℝ from real_inner_comm _ _]
    obtain ⟨g, hg⟩ := W.surjective (basis i)
    by_cases hn : ∃ x y, g x ≠ g y
    · have hbound := heig (eigenvalues i) g (hgEig g _ (hg.symm ▸ he)) hn
      have h := mul_le_mul_of_nonneg_right hbound (sq_nonneg ⟪basis i, W F⟫_ℝ)
      nlinarith only [h]
    · push_neg at hn
      have hzero : ⟪basis i, W F⟫_ℝ = 0 := by
        rw [← hg, hinnerW]
        cases isEmpty_or_nonempty S with
        | inl h => simp [mean]
        | inr h =>
          obtain ⟨x⟩ := h
          rw [show g = (fun _ => g x) from funext fun y => hn y x]
          simp only [mean, mul_left_comm (μ _) (g x), ← Finset.mul_sum,
            show ∑ y, μ y * F y = 0 from hcenter, mul_zero]
      simp [hzero]
  have hvar : ⟪W F, W F⟫_ℝ = variance μ f := by
    rw [hinnerW]
    simp only [variance, pow_two, F, m]
  have henergy : ⟪W F, A (W F)⟫_ℝ = dirichlet μ P f := by
    rw [hAW, hinnerW]
    have hs (x : S) : F x - step P F x = f x - step P f x := by
      change (f x - m) - step P (fun y => f y - m) x = _
      rw [markov_step_center P hP]
      ring
    have hstationary : ∑ x, μ x * (f x - step P f x) = 0 := by
      have hm := mean_step hP hrev f
      simpa only [mul_sub, Finset.sum_sub_distrib, mean] using sub_eq_zero.mpr hm.symm
    have ht (x : S) : μ x * (F x * (f x - step P f x)) =
        μ x * (f x * (f x - step P f x)) - m * (μ x * (f x - step P f x)) := by
      dsimp only [F]
      ring
    simp only [hs, dirichlet, mean, ht, Finset.sum_sub_distrib,
      ← Finset.mul_sum, hstationary, mul_zero, sub_zero]
  rwa [hvar, henergy] at hq
theorem eigen_gap_of_lipschitz {P : S → S → ℝ} (D : S → S → ℝ)
    (hD : ∀ x y, x ≠ y → 0 < D x y) (hdiag : ∀ x, 0 ≤ D x x) (a α : ℝ)
    (hc : ∀ (L : ℝ), 0 ≤ L → ∀ f : S → ℝ,
      (∀ x y, |f x - f y| ≤ L * D x y) →
      ∀ x y, |step P f x - step P f y| ≤ (1 - α) * L * D x y)
    (g : S → ℝ) (hg : ∀ x, step P g x = (1 - a) * g x)
    (hne : ∃ x y, g x ≠ g y) : α ≤ a := by
  obtain ⟨x₀, y₀, hxy₀⟩ := hne
  let R (p : S × S) := |g p.1 - g p.2| / D p.1 p.2
  let U : Finset (S × S) := Finset.univ
  have hU : U.Nonempty := ⟨(x₀, y₀), Finset.mem_univ _⟩
  let L := U.sup' hU R
  have hmax (x y : S) : R (x,y) ≤ L := Finset.le_sup' R (Finset.mem_univ (x,y))
  have hL : 0 < L := (div_pos (abs_pos.mpr (sub_ne_zero.mpr hxy₀))
    (hD x₀ y₀ (fun h => hxy₀ (congrArg g h)))).trans_le (hmax x₀ y₀)
  have hgLip (x y : S) : |g x - g y| ≤ L * D x y := by
    by_cases h : x = y
    · subst y
      rw [sub_self, abs_zero]
      exact mul_nonneg hL.le (hdiag x)
    · exact (div_le_iff₀ (hD x y h)).mp (hmax x y)
  obtain ⟨z, _, hz⟩ := Finset.exists_mem_eq_sup' hU R
  have hxy : z.1 ≠ z.2 := by
    intro h
    have he : R z = 0 := by simp [R, h]
    exact hL.ne' (hz.trans he)
  have hp : 0 < D z.1 z.2 := hD _ _ hxy
  have hz' : |g z.1 - g z.2| = L * D z.1 z.2 :=
    (div_eq_iff hp.ne').mp hz.symm
  have h := hc L hL.le g hgLip z.1 z.2
  rw [hg, hg, ← mul_sub, abs_mul, hz', mul_assoc] at h
  have h' := le_of_mul_le_mul_right h (mul_pos hL hp)
  exact by linarith only [h', le_abs_self (1 - a)]

attribute [local instance high] stateFintype
set_option maxHeartbeats 500000
variable {n d : ℕ} (G : Graph n) {z : ℝ}

theorem bit_var_pos (hz : 0 < z) (i : Fin n) : 0 < variance (law G z) (bit G i) := by
  let X : State G := ⟨{i}, by simp [SimpleGraph.isIndepSet_iff]⟩
  exact variance_pos_of_ne (μ := law G z) (hardCore_pos G _ (fun _ => hz))
    (bit G i) (x := X) (y := emptyState G) (by simp [bit,X,emptyState])

theorem small_gap [Nonempty (Fin n)] (hz : 0 < z)
    (hd : ∀ i, degreeInto G Finset.univ i ≤ d) (hs : z * d ≤ 1 / 2) :
    1 / (2 * (n:ℝ)) ≤ gap G z := by
  obtain ⟨hp,hk,hr,_⟩ := thermal G hz
  rw [gap_bridge]
  refine gap_of_poincare ⟨_, bit_var_pos G hz (Classical.arbitrary _)⟩ ?_
  apply gapAtLeast_of_reversible_eigen hp (hardCore_pos G _ (fun _ => hz)) hk hr
  intro a g hg hn
  apply eigen_gap_of_lipschitz (occupationHamming G)
    (fun x y ne => zero_lt_one.trans_le (occupationHamming_one_le G x y ne))
    (fun x => (occupationHamming_self G x).ge) _ _ _ g hg hn
  simpa only [one_div, Fintype.card_fin] using heatBath_hamming_contraction G z hz hd hs

theorem small_tv [Nonempty (Fin n)] (hz : 0 < z)
    (hd : ∀ i, degreeInto G Finset.univ i ≤ d) (hs : z * d ≤ 1 / 2)
    (t : ℕ) (X : State G) :
    distAt G z t X ≤ n * Real.exp (-(t:ℝ) / (2*n)) := by
  obtain ⟨hp,hk,hr,_⟩ := thermal G hz
  let N : ℝ := Fintype.card (Fin n)
  let a := (2 * N)⁻¹
  have hN : 1 ≤ N := by
    change (1 : ℝ) ≤ Fintype.card (Fin n)
    exact_mod_cast (show 1 ≤ Fintype.card (Fin n) from Fintype.card_pos)
  have hr0 : 0 ≤ 1 - a := sub_nonneg.mpr
    (inv_le_one_of_one_le₀ (show 1 ≤ 2 * N by linarith))
  have ht := tv_iterate_of_lipschitz_contraction hk hr hp
    (occupationHamming G) N (1 - a) hr0 (occupationHamming_self G) (occupationHamming_one_le G)
    (occupationHamming_le G) (heatBath_hamming_contraction G z hz hd hs) t X
  have hpow : (1 - a)^t ≤ Real.exp (-(t : ℝ) * a) := by
    rw [show -(t : ℝ) * a = (t : ℝ) * (-a) by ring, Real.exp_nat_mul]
    exact pow_le_pow_left₀ hr0 (by simpa only [sub_eq_add_neg, add_comm] using Real.add_one_le_exp (-a)) t
  have h := ht.trans (mul_le_mul_of_nonneg_left hpow (zero_le_one.trans hN))
  rw [dist_bridge]
  simpa only [a,N,Fintype.card_fin,div_eq_mul_inv] using h

theorem small_first [Nonempty (Fin n)] (hz : 0 < z)
    (hd : ∀ i, degreeInto G Finset.univ i ≤ d) (hs : z * d ≤ 1 / 2)
    {ε : ℝ} (he : 0 < ε) (he' : ε ≤ 1 / 2) :
    ∃ t, First G z ε t ∧ (t : ℝ) ≤ 4 * n * Real.log (n / ε) := by
  obtain ⟨t, ht, hit⟩ := heatBath_mixesBy_small_activity G z hz hd hs ε he he'
  have hex : ∃ u, Hit (law G z) (heatBath G z) ε u := ⟨t,hit⟩
  refine ⟨Nat.find hex, (first_bridge G z ε _).mpr ⟨Nat.find_spec hex,fun _ h => Nat.find_min hex h⟩, ?_⟩
  rw [Fintype.card_fin] at ht
  exact le_trans (Nat.cast_le.mpr (Nat.find_min' hex hit)) ht

end
end Transition.Small
