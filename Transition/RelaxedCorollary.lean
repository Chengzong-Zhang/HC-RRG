import Transition.RelaxedRange
namespace Transition.Relaxed
open Real Filter P8Hardcore
noncomputable section
open Classical

/-- The two additional first-moment bounds from §§3 and 5 and the partition lower bound. -/
def GraphEstimates : Prop := ∀ᶠ d : ℕ in atTop, WithHighProbabilityDegree d fun _ G =>
  ∀ s, Scale d s → graphBounds G d s ∧ lowerSize G d s

variable {n : ℕ} (G : Graph n)
def boundedCut (d : ℕ) (v b : ℝ) :=
  IsProbability (law G (exp b)) ∧
  ThinCut (law G (exp b)) (fun X Y =>
    (((X.val \ Y.val).card + (Y.val \ X.val).card : ℕ) : ℝ) ≤
      (1/20)*Real.sqrt (v/L d)*N n d)
    ((1/320)*N n d*height d v)

def prescribedStart (d : ℕ) (s v b : ℝ) :=
  ∀ X : State G, anchorSize n d s false ≤ X.val.card →
    1 - exp (-(1/320)*N n d*height d v) ≤
      distAt G (exp b) ⌈exp ((1/320)*N n d*height d v)⌉₊ X

def boundedSlow (d : ℕ) (v b : ℝ) :=
  ∀ P : State G → State G → ℝ, IsKernel P → evolve P (law G (exp b)) = law G (exp b) →
    (∀ X Y, 0 < P X Y →
      (((X.val \ Y.val).card + (Y.val \ X.val).card : ℕ) : ℝ) ≤
        (1/20)*Real.sqrt (v/L d)*N n d) →
    (∀ t, Hit (law G (exp b)) P (1/4) t → exp ((1/320)*N n d*height d v) ≤ t) ∧
    (IsReversible (law G (exp b)) P →
      spectralGap (law G (exp b)) P ≤ exp (-(1/320)*N n d*height d v))

def BoundedStrips : Prop := ∃ K : ℝ, 0 < K ∧ ∀ᶠ d : ℕ in atTop,
  WithHighProbabilityDegree d fun _ H =>
    ∀ s, Scale d s → ∀ v, K * width d ≤ v → v ≤ 0.01/L d →
      (∀ β, Turn d s β → ∀ b, β+v ≤ b → b ≤ Real.log 1.05 → boundedCut H d v b) ∧
      (∀ β, RelaxTurn d s β → ∀ b, β+v ≤ b → b ≤ Real.log 1.05 → prescribedStart H d s v b)

/-- R2, 1151–1155 and 969–989 with the short-layer cutoff and explicit absolute constants. -/
def Corollary53 : Prop := Thresholds ∧ OrderedThresholds ∧
  ∃ K : ℝ, 0 < K ∧ ∀ᶠ d : ℕ in atTop,
  WithHighProbabilityDegree d fun _ H =>
    ∀ s, Scale d s → ∀ v, K * width d ≤ v → v ≤ 0.01/L d →
      (∀ β, Turn d s β → ∀ b, β+v ≤ b → b ≤ Real.log 1.05 → boundedSlow H d v b) ∧
      (∀ β, RelaxTurn d s β → ∀ b, β+v ≤ b → b ≤ Real.log 1.05 → prescribedStart H d s v b)

theorem bounded_strips (hshort : ShortLayers) (hcoarse : Profile41) (hg : GraphEstimates) :
    BoundedStrips := by
  obtain ⟨C,hC,hF⟩ := hshort
  obtain ⟨D,hD,hA⟩ := hcoarse
  refine ⟨1000*(C+1),by positivity,?_⟩
  filter_upwards [hF,hA,hg,large_degree,coarse_errors hD,ordered_thresholds]
    with d hf ha hb hd he ht
  obtain ⟨m,hm⟩ := eventually_atTop.1 (budget_size hd.1 (by linarith [hd.2]))
  have h1 := whp_pair hf ha (C:=fun n H =>
    (∀ s, Scale d s → ∀ β, (Turn d s β → shortLayers H d s true β C) ∧
      (RelaxTurn d s β → shortLayers H d s false β C)) ∧
    (∀ s, Scale d s → coarseLayers H d s D)) (fun _ _ _ x y => ⟨x,y⟩)
  have h2 := whp_pair h1 hb (C:=fun n H =>
    (∀ s, Scale d s → ∀ β, (Turn d s β → shortLayers H d s true β C) ∧
      (RelaxTurn d s β → shortLayers H d s false β C)) ∧
    (∀ s, Scale d s → coarseLayers H d s D) ∧
    (∀ s, Scale d s → graphBounds H d s ∧ lowerSize H d s))
    (fun _ _ _ x y => ⟨x.1,x.2,y⟩)
  intro ε hε
  obtain ⟨l,hl⟩ := h2 ε hε
  refine ⟨max m l,fun n hn hp hdn => ?_⟩
  obtain ⟨hsz,hbig⟩ := hm n ((le_max_left _ _).trans hn)
  haveI : NeZero n := ⟨(hd.1.trans hdn).ne'⟩
  have hn' : 0 < N n d := by
    exact div_pos (Nat.cast_pos.mpr (hd.1.trans hdn)) (Nat.cast_pos.mpr hd.1)
  refine le_trans (hl n ((le_max_right _ _).trans hn) hp hdn) (prob_mono ?_)
  intro H hh s hs v hv hu
  have hbudget := budget hd.1 hd.2 hn' hC hv hu hsz hbig
  obtain ⟨β₀,hβ₀,_⟩ := (ht s hs).2.1
  obtain ⟨hbound,hsize⟩ := hh.2.2 s hs
  have hc := hh.2.1 s hs
  refine ⟨fun β hβ b hlo hhi => ⟨probability_law H (exp_pos b),?_⟩,?_⟩
  · exact range_cut H hbudget hs hβ hlo hhi ((hh.1 s hs β).1 hβ) hbound
      ((hh.1 s hs β₀).2 hβ₀).1 hc he
  · exact fun β hβ b hlo hhi => range_start H hbudget hs hβ hlo hhi
      ((hh.1 s hs β).2 hβ) hbound hc he hsize

theorem corollary53_of_strips (hs : BoundedStrips) : Corollary53 := by
  obtain ⟨K,hK,h⟩ := hs
  refine ⟨thresholds_proved,ordered_thresholds,K,hK,?_⟩
  filter_upwards [h] with d hd
  intro ε hε
  obtain ⟨m,hm⟩ := hd ε hε
  refine ⟨m,fun n hn hp hdn => le_trans (hm n hn hp hdn) (prob_mono ?_)⟩
  intro H hh s hS v hv hu
  obtain ⟨hcut,hstart⟩ := hh s hS v hv hu
  refine ⟨?_,hstart⟩
  intro β hβ b hlo hhi P hk hstat hstep
  obtain ⟨hμ,ht⟩ := hcut β hβ b hlo hhi
  simpa only [neg_mul] using thin_cut_slow hμ hk hstat hstep ht

theorem corollary53_of_profiles (hshort : ShortLayers) (hcoarse : Profile41)
    (hg : GraphEstimates) : Corollary53 :=
  corollary53_of_strips (bounded_strips hshort hcoarse hg)
end
end Transition.Relaxed
