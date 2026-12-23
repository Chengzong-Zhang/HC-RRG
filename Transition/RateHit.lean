import Transition.RateDeletion

namespace Transition.Band
noncomputable section
open Finset Classical MeasureTheory
variable {V : Type} {d : ℕ} {N : V → Fin d → V} {a : Forward N} {l : ℝ}
  {ν : Measure (V → Bool)} {S : Finset V} {g : (V → Bool) → ℝ}
  {x : ↑S → Bool} {i : ↑S}

def hit (x : ↑S → Bool) (g : (V → Bool) → ℝ) (s : V → Bool) :=
  if readSpin S s = x then g s else 0

def mask (N : V → Fin d → V) (i : ↑S) (x : ↑S → Bool) (g : (V → Bool) → ℝ)
    (s : V → Bool) := if available N i.val (plug S s x) then g s else 0

def Test (S : Finset V) (g : (V → Bool) → ℝ) :=
  Measurable[outside S] g ∧ ∀ s, 0 ≤ g s ∧ g s ≤ 1

theorem Test.hit_measurable (h : Test S g) (x : ↑S → Bool) : Measurable (hit x g) :=
  Measurable.ite (read_measurable S x) (h.1.mono (outside_sub _) le_rfl) measurable_const

theorem Test.hit_bounds (h : Test S g) (x : ↑S → Bool) (s : V → Bool) :
    0 ≤ hit x g s ∧ hit x g s ≤ 1 := by
  unfold hit
  split
  · exact h.2 _
  · exact ⟨le_rfl,zero_le_one⟩

theorem Test.mask (h : Test S g) (N : V → Fin d → V) (i : ↑S) (x : ↑S → Bool) :
    Test S (mask N i x g) := by
  constructor
  · have hm : MeasurableSet[outside S] {s | available N i.val (plug S s x)} := by
      simp only [available,Set.setOf_forall]
      exact MeasurableSet.iInter fun j => plug_measurable x (N i.val j)
        (measurableSet_singleton false)
    exact Measurable.ite hm h.1 measurable_const
  · intro s
    unfold Band.mask
    split
    · exact h.2 _
    · exact ⟨le_rfl,zero_le_one⟩

theorem Test.fixed (h : Test S g) (s : V → Bool) (i : ↑S) (b : Bool) :
    g (Function.update s i.val b) = g s := by
  apply exterior_eq h.1
  intro j hj
  exact Function.update_of_ne (show j ≠ i.val from fun e => hj (e.symm ▸ i.property)) _ _

theorem read_switch (hi : x i = true) (s : V → Bool) :
    readSpin S (Function.update s i.val true) = x ↔
      readSpin S (Function.update s i.val false) = clear x i := by
  rw [funext_iff,funext_iff]
  apply forall_congr'
  intro j
  by_cases hji : j = i
  · subst j
    simp [readSpin,clear,hi]
  · simp only [readSpin,clear,Function.update_of_ne hji,
      Function.update_of_ne (show j.val ≠ i.val from fun e => hji (Subtype.ext e))]

theorem plug_free (ht : TreeShape a) (hi : x i = true) (s : V → Bool)
    (he : readSpin S (Function.update s i.val false) = clear x i) :
    available N i.val (plug S s x) ↔ available N i.val s := by
  have hu := (read_switch hi s).mpr he
  unfold available
  apply forall_congr'
  intro j
  by_cases hj : N i.val j ∈ S
  · have hh := congrFun hu ⟨N i.val j,hj⟩
    simp only [readSpin,Function.update_of_ne (ht.loopless i.val j)] at hh
    simp only [plug,dif_pos hj,hh]
  · simp [plug,hj]

theorem resample_hit (ht : TreeShape a) (hl : 0 ≤ l) (hi : x i = true) (h : Test S g)
    (s : V → Bool) :
    resample N l i.val (hit x g) s =
      l * resample N l i.val (hit (clear x i) (mask N i x g)) s := by
  have h₀ : readSpin S (Function.update s i.val false) ≠ x := by
    intro he
    have hh := congrFun he i
    simp [readSpin,hi] at hh
  have h₁ : readSpin S (Function.update s i.val true) ≠ clear x i := by
    intro he
    have hh := congrFun he i
    simp [readSpin,clear] at hh
  have hx : x ≠ clear x i := by
    intro he
    have hh := congrFun he i
    simp [clear,hi] at hh
  have hm := h.mask N i x
  simp only [resample,hit,h.fixed,hm.fixed,if_neg h₀]
  unfold mask
  by_cases he : readSpin S (Function.update s i.val false) = clear x i
  · rw [plug_free ht hi s he]
    by_cases hf : available N i.val s
    · simp only [hf,decide_true,h₁,hx,if_false,he,if_true,(read_switch hi s).mpr he]
      field_simp
      <;> ring
    · simp [hf,h₀]
  · have hh := mt (read_switch hi s).mp he
    by_cases hf : available N i.val s
    · simp [hf,hh,he,h₁]
    · simp [hf,h₀,he]

theorem SingleSite.hit_clear (hs : SingleSite N ν l) (ht : TreeShape a) (hl : 0 ≤ l)
    (hi : x i = true) (h : Test S g) :
    (∫ s, hit x g s ∂ν) = l * ∫ s, hit (clear x i) (mask N i x g) s ∂ν := by
  have hm := h.mask N i x
  rw [hs i.val _ (h.hit_measurable x) (h.hit_bounds x),
    hs i.val _ (hm.hit_measurable (clear x i)) (hm.hit_bounds _),← integral_const_mul]
  exact integral_congr_ae (Filter.Eventually.of_forall (resample_hit ht hl hi h))

end
end Transition.Band
#print axioms Transition.Band.SingleSite.hit_clear
