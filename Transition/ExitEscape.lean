import Transition.ExitKilled
import Transition.Clock

namespace Transition.ExitPath
open P8Hardcore Finset Real Filter
noncomputable section
open Classical

/-- The independent-set partition sum is bounded by the sum over all subsets. -/
theorem partition_all {V : Type} [Fintype V] (G : SimpleGraph V) {z : ℝ} (hz : 0 ≤ z) :
    partition G (fun _ => z) ≤ (1+z)^Fintype.card V := by
  let w : Finset V → ℝ := fun Y => ∏ _ ∈ Y, z
  have he : partition G (fun _ => z) =
      ∑ Y ∈ univ.filter (fun Y : Finset V => G.IsIndepSet (Y : Set V)), w Y := by
    simpa only [subtype_univ,partition,weight] using
      sum_subtype_eq_sum_filter (s:=univ) (p:=fun Y : Finset V => G.IsIndepSet (Y : Set V)) w
  rw [he]
  refine le_trans (sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
    (fun Y _ _ => prod_nonneg fun _ _ => hz)) (le_of_eq ?_)
  rw [← powerset_univ,← prod_one_add]
  simp [w]

def minBase (d : ℕ) := min 1 (power d (-0.01)) / 3

theorem minBase_bounds {d : ℕ} (hd : 0 < d) : 0 < minBase d ∧ minBase d ≤ 1 := by
  unfold minBase power
  exact ⟨by positivity, (div_le_iff₀ (by norm_num : (0:ℝ)<3)).mpr
    ((min_le_left _ _).trans (by norm_num))⟩

variable {n d : ℕ} {z b : ℝ} (G : Graph n)

theorem law_min (hd : 0 < d) (hl : power d (-0.01) ≤ z) (hu : z ≤ 1.05)
    (X : State G) : minBase d ^ n ≤ law G z X := by
  have hm := (minBase_bounds hd).1
  have hp : 0 < power d (-0.01) := by unfold power; positivity
  have hz : 0 < z := hp.trans_le hl
  have hh : partition G (fun _ => z) ≤ (3:ℝ)^n := by
    apply le_trans (partition_all G hz.le)
    rw [Fintype.card_fin]
    exact pow_le_pow_left₀ (by positivity) (by linarith) _
  rw [law,hardCore,le_div_iff₀ (partition_pos _ _ fun _ => hz.le)]
  refine le_trans (mul_le_mul_of_nonneg_left hh (pow_nonneg hm.le n)) ?_
  rw [← mul_pow,minBase,div_mul_cancel₀ _ (by norm_num),weight,prod_const]
  have hc : X.val.card ≤ n := by simpa using card_le_univ X.val
  exact (pow_le_pow_of_le_one (by positivity) (min_le_left _ _) hc).trans
    (pow_le_pow_left₀ (by positivity) (le_trans (min_le_right _ _) hl) _)

def timeFactor (d : ℕ) (γ q : ℝ) := (2*q - log (minBase d)) / γ

theorem timeFactor_pos (hd : 0 < d) {γ q : ℝ} (hg : 0 < γ) (hq : 0 < q) :
    0 < timeFactor d γ q :=
  div_pos (by linarith [log_nonpos (minBase_bounds hd).1.le (minBase_bounds hd).2]) hg

theorem time_bound (hd : 0 < d) {γ q : ℝ} (hg : 0 < γ) (n : ℕ) :
    exp (-γ * ⌈timeFactor d γ q * n⌉₊) ≤ minBase d ^ n * exp (-q*n)^2 := by
  have h := mul_le_mul_of_nonneg_left (Nat.le_ceil (timeFactor d γ q * n)) hg.le
  have he : γ * (timeFactor d γ q * n) = (2*q - log (minBase d))*n := by
    unfold timeFactor
    field_simp
  rw [he] at h
  have hp : minBase d ^ n = exp (n*log (minBase d)) := by
    rw [exp_nat_mul,exp_log (minBase_bounds hd).1]
  rw [hp,pow_two,← exp_add,← exp_add,exp_le_exp]
  linarith

theorem linear_escape [NeZero n] (S : State G) (hd : 0 < d) {γ q : ℝ} (hg : 0 < γ)
    (hl : power d (-0.01) ≤ z) (hu : z ≤ 1.05)
    (he : ∀ f, (∀ X, ¬ inRegion G d S X → f X = 0) →
      γ * normSq (law G z) f ≤ dirichlet (law G z) (heatBath G z) f) (X : State G) :
    stay G d z S ⌈timeFactor d γ q * n⌉₊ X ≤ exp (-q*n) := by
  have hz : 0 < z := lt_of_lt_of_le (by unfold power; positivity) hl
  have hh := (stay_point G d S hz he ⌈timeFactor d γ q * n⌉₊ X).trans
    (time_bound (q:=q) hd hg n)
  have h1 := mul_le_mul_of_nonneg_right (law_min G hd hl hu X)
    (sq_nonneg (stay G d z S ⌈timeFactor d γ q * n⌉₊ X))
  have h2 := le_of_mul_le_mul_left (h1.trans hh) (pow_pos (minBase_bounds hd).1 n)
  nlinarith [exp_pos (-q*n)]

def EscapeEnergy := Thresholds ∧ ∀ᶠ d : ℕ in atTop, ∃ γ : ℝ, 0 < γ ∧
    WithHighProbabilityDegree d fun m H =>
    ∀ s b₁, Scale d s → Turn d s b₁ →
    ∀ z : ℝ, power d (-0.01) ≤ z → z ≤ exp (b₁ - power d (-0.2)) →
    ∀ S : State H, ⌊(s - power d (-0.33))*N m d⌋₊ ≤ S.val.card →
      ∀ f, (∀ X, ¬inRegion H d S X → f X = 0) →
        γ * normSq (law H z) f ≤ dirichlet (law H z) (heatBath H z) f

theorem escape_iff_energy : Escape ↔ EscapeEnergy := by
  constructor
  · rintro ⟨ht,hh⟩
    refine ⟨ht,?_⟩
    filter_upwards [hh] with d hd
    obtain ⟨γ,hg,h⟩ := hd
    obtain ⟨_,_,he⟩ := h 1 zero_lt_one
    refine ⟨γ,hg,fun ε hε => ?_⟩
    obtain ⟨m,hm⟩ := he ε hε
    exact ⟨m,fun n hn hp hdn => (hm n hn hp hdn).trans (prob_mono
      (fun _ hG s b hs hb z hl hu S hS => (hG s b hs hb z hl hu S hS).1))⟩
  · rintro ⟨ht,hh⟩
    refine ⟨ht,?_⟩
    filter_upwards [hh,eventually_gt_atTop 0] with d he hd
    obtain ⟨γ,hg,h⟩ := he
    refine ⟨γ,hg,fun q hq => ⟨timeFactor d γ q,timeFactor_pos hd hg hq,fun ε hε => ?_⟩⟩
    obtain ⟨m,hm⟩ := h ε hε
    refine ⟨m,fun n hn hp hdn => (hm n hn hp hdn).trans (prob_mono ?_)⟩
    intro H hG s b hs hb z hl hu S hS
    haveI : NeZero n := ⟨(hd.trans hdn).ne'⟩
    have hu' : z ≤ 1.05 := by
      refine hu.trans (le_trans (exp_le_exp.mpr ?_) (exp_log (by norm_num : (0:ℝ)<1.05)).le)
      exact (sub_le_self b (by unfold power; positivity)).trans hb.2.1.le
    exact ⟨hG s b hs hb z hl hu S hS,linear_escape H S hd hg hl hu' (hG s b hs hb z hl hu S hS)⟩
end
end Transition.ExitPath
