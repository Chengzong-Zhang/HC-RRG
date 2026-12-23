import Transition.SmallActivityMoments
import Transition.SmallActivityAffine
import Transition.SmallActivityScale
import Transition.SmallActivityTilt

namespace Transition.Local
open P8Hardcore Finset Real
noncomputable section
open Classical
set_option maxHeartbeats 1000000

/-- Spectral independence, in the exact tilted form required by the
finite entropy calculation, simultaneously for every exterior fiber. -/
theorem bounded_fiber_tilt {n d : ℕ} (G : Graph n) (hd : DegreeLE G d)
    (i j : Fin n) (ha : (puncture G i j).IsAcyclic) {z q : ℝ}
    (hz : 0 < z) (hq : 0 < q) (hq' : q ≤ z/3^(d+1)) (hq'' : q ≤ 1/3)
    (u : Fin n → ℝ) (hu : ∀ k, z ≤ u k ∧ u k ≤ 1.05) :
    FiberTilt G (hardCore G u) (1000/q^2) := by
  intro B X f
  let μ := hardCore G u
  let ν := fiberK G μ B X
  let g := fun k => condSq G μ f (B.erase k)
  let m := mean ν (fun Y => (f Y)^2)
  let c := 1000/q^2
  let Y := signal B g c m
  change 0 < m → ∀ t ∈ Set.Icc (0:ℝ) 1, variance (tiltedLaw ν Y t) Y ≤
    (∑ k ∈ B, variance ν (g k)) / (c*m^2)
  intro hm t ht
  have hp (k) := hz.trans_le (hu k).1
  have hμ (Z) : 0 < μ Z := hardCore_pos G u hp Z
  choose a b hab using affine_exists G B X μ f hμ
  have he (k) : mean ν (g k) = m := by
    rw [show g k = step (fiberK G μ (B.erase k)) (fun Z => (f Z)^2)
      from (fiber_cond G μ _ f).symm]
    exact mean_step (fiber_kernel G μ _ hμ) (fiber_restrict G μ B X (erase_subset k B)) _
  have hb (k) (hk : k ∈ B) :
      q*|b k| ≤ m ∧ q^2*(b k)^2 ≤ variance ν (g k) := by
    obtain ⟨h1,h2,h3,h4⟩ := hab k
    have h := affine_bound G B X u hd hz hu hq hq' hq'' k (g k) h1 h2 h3
      (fun Z hZ => h4 Z hZ hk)
    exact ⟨h.1.trans_eq (he k), h.2⟩
  have hzero (k) (hk : k ∉ B) : b k = 0 :=
    (hab k).2.2.1 (fun h => hk (mem_filter.mp h).1)
  let r := fun k => b k / (c*m)
  let v := fun k => restricted G B X u k * exp (t * r k)
  have hrv (k) : 0 ≤ v k :=
    mul_nonneg (restricted_nonneg G B X u (fun k => (hp k).le) k) (exp_pos _).le
  have hv (k) : v k ≤ 2 := by
    apply field_bound hq (by linarith) hm (show c = 1000/q^2 from rfl) ht
    · unfold restricted
      split
      · exact (hu _).2
      · norm_num
    · by_cases hk : k ∈ B
      · exact (hb k hk).1
      · simpa [hzero k hk] using hm.le
  have hy (Z) (hZ : Z ∈ extFiber G B X) : Y Z =
      (∑ k ∈ B, a k)/(c*m) + linear G r (freePart G B Z) :=
    signal_affine G B X (g:=g) (a:=a) (b:=b) (fun k => (hab k).2.2.2) c m Z hZ
  refine (variance_tilt G B X u hp hy t).trans_le ?_
  exact (single_fin G v i j ha hrv hv r).trans
    (cost_sum hq hm rfl B b (fun k => variance ν (g k)) hzero (fun k hk => (hb k hk).2))

end
end Transition.Local

namespace Transition
open Local
noncomputable section

/-- The block factorization used in §9, proved from leaf elimination
and finite-dimensional entropy inequalities without a CLV assumption. -/
theorem block_input : BlockInput := by
  apply block_of_tilt
  intro d _ z hz _
  let q := min (z/3^(d+1)) (1/3)
  have hq : 0 < q := by unfold q; positivity
  refine ⟨1000/q^2,by positivity,?_⟩
  intro n G hd h u hu
  obtain ⟨i,j,ha⟩ := h
  exact bounded_fiber_tilt G hd i j ha hz hq (min_le_left _ _) (min_le_right _ _) u hu

end
end Transition
#print axioms Transition.block_input
