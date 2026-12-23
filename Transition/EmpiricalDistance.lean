import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric
import Mathlib.Analysis.Normed.Group.Tannery
import Transition.EmpiricalCylinderLimit
import Transition.EmpiricalFlip
import Transition.Lemma191Semantic

namespace Transition.Empirical
open Classical Finset Band MeasureTheory Address P8Hardcore Native191
noncomputable section
set_option maxHeartbeats 1250000
abbrev CylinderTest (q : ℕ) := Σ S : Finset (Address q), ↑S → Bool

structure CylinderSystem (q : ℕ) where
  test : ℕ → CylinderTest q
  onto : Function.Surjective test
  radius : ℕ → ℕ
  inside : ∀ k, (test k).1 ⊆ addressBall (radius k) root
  weight : ℕ → ℝ
  positive : ∀ k, 0 < weight k
  budget : Summable (fun k => weight k * (addressBall (radius k) (root (q := q))).card)

namespace CylinderSystem
variable {q : ℕ}

theorem ball_nonempty (r : ℕ) : 1 ≤ (addressBall r (root (q := q))).card :=
  Finset.card_pos.mpr ⟨root,(mem_addressBall _ _ _).mpr ⟨.nil,Nat.zero_le _⟩⟩

theorem exists_system (q : ℕ) : Nonempty (CylinderSystem q) := by
  letI : Nonempty (CylinderTest q) := ⟨⟨∅,fun _ => false⟩⟩
  obtain ⟨e,he⟩ := exists_surjective_nat (CylinderTest q)
  let p (v : Address q) : (tree q).Walk root v :=
    Classical.choice ((Address.isTree q).1.preconnected root v)
  let r (k : ℕ) := (e k).1.sup (fun x => (p x).length)
  let b (k : ℕ) : ℝ := (addressBall (r k) (root (q := q))).card
  have hb (k : ℕ) : 0 < b k := Nat.cast_pos.mpr (ball_nonempty (q := q) (r k))
  refine ⟨e,he,r,?_,fun k => (1/2:ℝ)^k / b k,fun k => div_pos (by positivity) (hb k),?_⟩
  · intro k x hx
    exact (mem_addressBall _ _ _).mpr ⟨p x,le_sup (f := fun x => (p x).length) hx⟩
  change Summable (fun k => (1/2:ℝ)^k / b k * b k)
  exact (summable_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)).congr
    (fun k => (div_mul_cancel₀ _ (hb k).ne').symm)

variable (C : CylinderSystem q)
def cost := ∑' k, C.weight k * (addressBall (C.radius k) (root (q := q))).card

def mass (P : Point q) (t : CylinderTest q) : ℝ :=
  (P : Measure (Address q → Bool)).real (readSpin t.1 ⁻¹' {t.2})

def delta (P Q : Point q) (k : ℕ) := C.weight k * |mass P (C.test k) - mass Q (C.test k)|
def distance (P Q : Point q) := ∑' k, C.delta P Q k

theorem sum_delta (P Q : Point q) : Summable (C.delta P Q) := by
  refine Summable.of_nonneg_of_le ?_ ?_ C.budget
  · exact fun k => mul_nonneg (C.positive k).le (abs_nonneg _)
  intro k
  apply mul_le_mul_of_nonneg_left _ (C.positive k).le
  have hm (R : Point q) : 0 ≤ mass R (C.test k) ∧ mass R (C.test k) ≤ 1 :=
    ⟨measureReal_nonneg,measureReal_le_one⟩
  refine le_trans (b := (1:ℝ)) ?_ (by exact_mod_cast ball_nonempty (q := q) (C.radius k))
  exact abs_sub_le_iff.mpr ⟨by linarith [(hm P).2,(hm Q).1],by linarith [(hm Q).2,(hm P).1]⟩

theorem symmetry (P Q : Point q) : C.distance P Q = C.distance Q P := by
  unfold distance delta
  exact tsum_congr fun k => by rw [abs_sub_comm]

theorem triangle (P Q R : Point q) : C.distance P R ≤ C.distance P Q + C.distance Q R := by
  unfold distance
  rw [← (C.sum_delta P Q).tsum_add (C.sum_delta Q R)]
  refine (C.sum_delta P R).tsum_le_tsum (fun k => ?_) ((C.sum_delta P Q).add (C.sum_delta Q R))
  simp only [Pi.add_apply,delta,← mul_add]
  exact mul_le_mul_of_nonneg_left (abs_sub_le _ _ _) (C.positive k).le

theorem separation (P Q : Point q) : C.distance P Q = 0 ↔ P = Q := by
  constructor
  · intro h
    have hmass (z : CylinderTest q) : mass P z = mass Q z := by
      obtain ⟨k,rfl⟩ := C.onto z
      have hle := (C.sum_delta P Q).sum_le_tsum ({k} : Finset ℕ)
        (fun j _ => mul_nonneg (C.positive j).le (abs_nonneg _))
      rw [sum_singleton] at hle
      change C.delta P Q k ≤ C.distance P Q at hle
      rw [h] at hle
      exact sub_eq_zero.mp (abs_nonpos_iff.mp (nonpos_of_mul_nonpos_right hle (C.positive k)))
    apply ProbabilityMeasure.toMeasure_injective
    have he (E : Set (Address q → Bool)) (hE : E ∈ measurableCylinders (fun _ : Address q => Bool)) :
        (P : Measure _) E = (Q : Measure _) E := by
      obtain ⟨S,A,_,rfl⟩ := (mem_measurableCylinders _).mp hE
      have hm : Measurable (Band.readSpin S) :=
        measurable_pi_lambda _ (fun i => measurable_pi_apply i.val)
      have hh : (P : Measure _).map (readSpin S) = (Q : Measure _).map (readSpin S) := by
        apply Measure.ext_of_singleton
        intro x
        rw [Measure.map_apply hm (measurableSet_singleton x),
          Measure.map_apply hm (measurableSet_singleton x)]
        exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp
          (hmass ⟨S,x⟩)
      have hA : MeasurableSet A := Set.toFinite A |>.measurableSet
      exact (Measure.map_apply hm hA).symm.trans ((congrArg (fun m : Measure (↑S → Bool) => m A)
        hh).trans (Measure.map_apply hm hA))
    exact ext_of_generate_finite _ generateFrom_measurableCylinders.symm
      isPiSystem_measurableCylinders he (he _ (univ_mem_measurableCylinders _))
  rintro rfl
  simp [distance,delta]

theorem change_bound {n : ℕ} {G : Graph n} (hn : 0 < n)
    (ρ : Fin n → Address q → Fin n)
    (hρ : ∀ j, Covers neighbor G (ρ j)) (ho : ∀ j, ρ j root = j)
    (i : Fin n) (s t : Fin n → Bool) (hst : ∀ j, j ≠ i → s j = t j) :
    C.distance (empiricalLaw (fullyRandomCover hn ρ hρ ho s))
      (empiricalLaw (fullyRandomCover hn ρ hρ ho t)) ≤ C.cost / n := by
  have he (u : Fin n → Bool) (k : ℕ) :
      mass (empiricalLaw (fullyRandomCover hn ρ hρ ho u)) (C.test k) =
        (fullyRandomCover hn ρ hρ ho u).freq (C.test k).1 (C.test k).2 :=
    RandomCover.spin_freq (fullyRandomCover hn ρ hρ ho u) _ _
  simp only [distance,delta,he,cost]
  exact empirical_flip hn ρ hρ ho i s t hst C.radius (fun k => (C.test k).1) (fun k => (C.test k).2)
    C.inside C.weight (fun k => (C.positive k).le) C.budget

theorem nonnegative (P Q : Point q) : 0 ≤ C.distance P Q :=
  tsum_nonneg fun k => mul_nonneg (C.positive k).le (abs_nonneg _)

open Filter
open scoped Topology

theorem of_cylinders {P : ℕ → Point q} {Q : Point q}
    (h : ∀ t : CylinderTest q, Tendsto (fun i => mass (P i) t) atTop (𝓝 (mass Q t))) :
    Tendsto (fun i => C.distance (P i) Q) atTop (𝓝 0) := by
  have hb (i k : ℕ) : ‖C.delta (P i) Q k‖ ≤
      C.weight k * (addressBall (C.radius k) (root (q := q))).card := by
    rw [Real.norm_eq_abs,abs_of_nonneg (show 0 ≤ C.delta (P i) Q k from
      mul_nonneg (C.positive k).le (abs_nonneg _))]
    apply mul_le_mul_of_nonneg_left _ (C.positive k).le
    have hm (R : Point q) : 0 ≤ mass R (C.test k) ∧ mass R (C.test k) ≤ 1 :=
      ⟨measureReal_nonneg,measureReal_le_one⟩
    refine le_trans (b := (1:ℝ)) ?_ (by exact_mod_cast ball_nonempty (q := q) (C.radius k))
    exact abs_sub_le_iff.mpr ⟨by linarith [(hm (P i)).2,(hm Q).1],
      by linarith [(hm Q).2,(hm (P i)).1]⟩
  have ha (k : ℕ) : Tendsto (fun i => C.delta (P i) Q k) atTop (𝓝 0) := by
    simpa only [delta,sub_self,abs_zero,mul_zero] using
      ((h (C.test k)).sub_const (mass Q (C.test k))).abs.const_mul (C.weight k)
  simpa only [distance,tsum_zero] using
    tendsto_tsum_of_dominated_convergence (f := fun i k => C.delta (P i) Q k) (g := fun _ => 0)
      C.budget ha (Eventually.of_forall hb)

theorem compact_subsequence (P : ℕ → Point q) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ Q : Point q,
      Tendsto (fun i => C.distance (P (φ i)) Q) atTop (𝓝 0) := by
  obtain ⟨φ,hφ,ν,hν,hh⟩ := spin_cylinder_subsequence (V := Address q) (fun i => (P i : Measure (Address q → Bool)))
    (fun i => inferInstance)
  exact ⟨φ,hφ,⟨ν,hν⟩,C.of_cylinders (P := P ∘ φ) (Q := ⟨ν,hν⟩) (fun t => hh t.1 t.2)⟩

theorem cylinders_iff {P : ℕ → Point q} {Q : Point q} :
    Tendsto (fun i => C.distance (P i) Q) atTop (𝓝 0) ↔
      ∀ t : CylinderTest q, Tendsto (fun i => mass (P i) t) atTop (𝓝 (mass Q t)) := by
  refine ⟨fun h t => ?_,C.of_cylinders⟩
  obtain ⟨k,rfl⟩ := C.onto t
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  filter_upwards [h.eventually (gt_mem_nhds (mul_pos (C.positive k) hε))] with i hi
  have hle := (C.sum_delta (P i) Q).sum_le_tsum ({k} : Finset ℕ)
    (fun j _ => mul_nonneg (C.positive j).le (abs_nonneg _))
  rw [sum_singleton] at hle
  rw [Real.dist_eq]
  exact lt_of_mul_lt_mul_left (hle.trans_lt hi) (C.positive k).le

end CylinderSystem
end
end Transition.Empirical
#print axioms Transition.Empirical.CylinderSystem.exists_system
#print axioms Transition.Empirical.CylinderSystem.symmetry
#print axioms Transition.Empirical.CylinderSystem.triangle
#print axioms Transition.Empirical.CylinderSystem.separation
#print axioms Transition.Empirical.CylinderSystem.change_bound
#print axioms Transition.Empirical.CylinderSystem.compact_subsequence
#print axioms Transition.Empirical.CylinderSystem.cylinders_iff

namespace Transition.Empirical.CylinderSystem
open Classical Finset Filter Band Native191 MeasureTheory Address
open scoped Topology BoundedContinuousFunction
noncomputable section
set_option maxHeartbeats 1200000

private theorem finite_test {V : Type} (f : (V → Bool) → ℝ)
    (hf : Continuous f) {ε : ℝ} (hε : 0 < ε) :
    ∃ S : Finset V, ∃ g : (↑S → Bool) → ℝ, ∀ x, |f x - g (readSpin S x)| ≤ ε := by
  let D (p : (V → Bool) × (V → Bool)) := |f p.1 - f p.2|
  have hD : Continuous D := ((hf.comp continuous_fst).sub (hf.comp continuous_snd)).abs
  let U (v : V) := {p : (V → Bool) × (V → Bool) | p.1 v ≠ p.2 v}
  have hU (v : V) : IsOpen (U v) :=
    (isClosed_eq ((continuous_apply v).comp continuous_fst)
      ((continuous_apply v).comp continuous_snd)).isOpen_compl
  have hh : {p | ε ≤ D p} ⊆ ⋃ v, U v := by
    rintro ⟨x,y⟩ hxy
    by_contra h
    have he : x = y := funext fun v => by
      by_contra hne
      exact h (Set.mem_iUnion.mpr ⟨v,hne⟩)
    change ε ≤ |f x - f y| at hxy
    rw [he,sub_self,abs_zero] at hxy
    exact (not_le_of_gt hε) hxy
  obtain ⟨S,hS⟩ := (isClosed_le continuous_const hD).isCompact.elim_finite_subcover U hU hh
  let extend (x : ↑S → Bool) (v : V) := if h : v ∈ S then x ⟨v,h⟩ else false
  refine ⟨S,f ∘ extend,fun x => ?_⟩
  apply le_of_not_gt
  intro hx
  have hxy : (x,extend (readSpin S x)) ∈ {p | ε ≤ D p} := hx.le
  obtain ⟨v,hv,hneq⟩ := Set.mem_iUnion₂.mp (hS hxy)
  exact hneq (show x v = extend (readSpin S x) v by simp [extend,hv,readSpin])

variable {q : ℕ}

theorem weak_of_cylinders {P : ℕ → Point q} {Q : Point q}
    (h : ∀ t : CylinderTest q, Tendsto (fun i => mass (P i) t) atTop (𝓝 (mass Q t))) :
    Tendsto P atTop (𝓝 Q) := by
  apply ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mpr
  intro f
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨S,g,hg⟩ := finite_test f f.continuous (show 0 < ε/4 by positivity)
  let F (R : Point q) := ∫ x, f x ∂(R : Measure _)
  let H (R : Point q) := ∫ x, g (readSpin S x) ∂(R : Measure _)
  have hc : Continuous (fun x => g (readSpin S x)) :=
    (continuous_of_discreteTopology (f:=g)).comp (continuous_pi fun i => continuous_apply i.val)
  have hfh (R : Point q) : |F R - H R| ≤ ε/4 := by
    unfold F H
    rw [← integral_sub (f.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
      (hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)), ← Real.norm_eq_abs]
    refine (norm_integral_le_of_norm_le_const (C := ε/4) ?_).trans ?_
    · exact Eventually.of_forall fun x => by rw [Real.norm_eq_abs]; exact hg x
    · simp
  have he (R : Point q) : H R = ∑ a, mass R ⟨S,a⟩ * g a :=
    (finite_integral (R : Measure _) (readSpin S) (read_measurable S) g).symm
  have ht : Tendsto (fun i => H (P i)) atTop (𝓝 (H Q)) := by
    simp only [he]
    exact tendsto_finset_sum _ fun a _ => (h ⟨S,a⟩).mul_const (g a)
  filter_upwards [Metric.tendsto_nhds.mp ht (ε/4) (by positivity)] with i hi
  change dist (F (P i)) (F Q) < ε
  rw [Real.dist_eq] at hi ⊢
  exact lt_of_le_of_lt (abs_sub_le _ (H (P i)) _) (by
    have h₁ := abs_sub_le (H (P i)) (H Q) (F Q)
    rw [abs_sub_comm (H Q) (F Q)] at h₁
    linarith only [h₁,hi,hfh (P i),hfh Q,hε])

theorem weak_iff (C : CylinderSystem q) {P : ℕ → Point q} {Q : Point q} :
    Tendsto P atTop (𝓝 Q) ↔ Tendsto (fun i => C.distance (P i) Q) atTop (𝓝 0) := by
  rw [C.cylinders_iff]
  refine ⟨fun h t => ?_,weak_of_cylinders⟩
  rcases t with ⟨S,x⟩
  let F : (Address q → Bool) →ᵇ ℝ :=
    ⟨⟨fun y => if readSpin S y = x then 1 else 0,
      (continuous_of_discreteTopology (f:=fun a : ↑S → Bool => if a = x then (1:ℝ) else 0)).comp
        (continuous_pi fun j => continuous_apply j.val)⟩,1,by
        intro y z
        change dist (if readSpin S y = x then (1:ℝ) else 0)
          (if readSpin S z = x then (1:ℝ) else 0) ≤ 1
        split_ifs <;> norm_num [Real.dist_eq]⟩
  have he (R : Point q) : (∫ y, F y ∂(R : Measure _)) = mass R ⟨S,x⟩ := by
    have h' := finite_integral (R : Measure _) (readSpin S) (read_measurable S)
      (fun a => if a = x then (1:ℝ) else 0)
    simp only [P8Hardcore.mean,mul_ite,mul_one,mul_zero,Finset.sum_ite_eq',mem_univ,ite_true] at h'
    exact h'.symm
  simpa only [he] using ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp h F

theorem compact (q : ℕ) : CompactSpace (Point q) := by
  obtain ⟨C⟩ := exists_system q
  letI : PseudoMetricSpace (Point q) := TopologicalSpace.pseudoMetrizableSpacePseudoMetric _
  apply isCompact_univ_iff.mp
  apply IsSeqCompact.isCompact
  intro P _
  obtain ⟨φ,hφ,Q,hQ⟩ := C.compact_subsequence P
  exact ⟨Q,Set.mem_univ _,φ,hφ,C.weak_iff.mpr hQ⟩

end
end Transition.Empirical.CylinderSystem

#print axioms Transition.Empirical.CylinderSystem.weak_iff
#print axioms Transition.Empirical.CylinderSystem.compact
