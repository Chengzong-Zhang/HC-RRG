import Transition.GeometryVacancyFieldAllSites
import Transition.GeometryVacancyFieldMarkovTest
namespace Transition.Field
noncomputable section
open Real P8Hardcore Finset Classical Filter Vacancy
variable {C l β : ℝ} {n d : ℕ} {G : Graph n} {H : Finset (Fin n)} {p : Fin n → ℝ}

open Band MeasureTheory
open scoped Topology
variable {q : ℝ} {V : Type} {N : V → Fin d → V} {v : V}
variable {ν : Measure (V → Bool)} [IsProbabilityMeasure ν]
  {m : ℕ → ℕ} {F : ∀ k, Graph (m k)} {s : ∀ k, Fin (m k) → Bool}
  {c : ∀ k, RandomCover N v (F k) (s k)}
  {x : (V → Bool) → Star d} {R : ℕ → ℕ}
variable {w : V} {b : Forward N} {hl : 0 ≤ l} {φ : ℕ → ℕ}

/-- The homogeneous tree Markov law, characterized by all parent-side cylinders.
On every directed edge, conditioning on any such cylinder leaves transition
probability q/(1-q) from a vacant parent, and zero from an occupied parent.
The assertions are for the whole component of the designated root. -/
def Homogeneous (b : Forward N) (v : V) (ν : Measure (V → Bool)) (l : ℝ) :=
  ∃ q, Reference d l q ∧ ∀ w, Reach N v w →
    (ν {ω | ω w = true}).toReal = q ∧
    ∀ i, ∀ S : Finset V, OtherSide b w i S → ∀ y : ↑S → Bool,
      (ν {ω | readSpin S ω = y ∧ ω (N w i) = true}).toReal =
        transfer q * (ν {ω | readSpin S ω = y ∧ ω w = false}).toReal

theorem homogeneous (ha : CoverLimit N v c ν id) (h : GibbsBalls b ν l hl)
    (ht : TreeShape b) (hr : ∀ᶠ k in atTop, ∀ i, ((F k).neighborSet i).ncard = d)
    (hq : Reference d l q) (hc : RootConstant N v ν l q) :
    Homogeneous b v ν l := by
  refine ⟨q,hq,?_⟩
  intro w hw
  obtain ⟨ψ,hψ,h₁⟩ := constant_fields ha h hr hc hw
  let R := fun k => 2*ψ k+1
  have hR : Tendsto R atTop atTop := tendsto_atTop_mono
    (show ψ ≤ R from fun k => by change ψ k ≤ 2*ψ k+1; omega) hψ.tendsto_atTop
  have h₂ : MarginalLimit b w hl ν q R := by
    filter_upwards [h₁] with ω hω
    intro i
    exact (hω i).congr (fun k => odd_read h w (ψ k) ω i)
  refine ⟨?_,fun i _ hs y => markov_probability h ht h₂ hR (by linarith [hq.2.1]) hs y⟩
  have h₃ : ∀ᵐ ω ∂ν, Tendsto (fun k => (h.balls w).field (R k) ω)
      atTop (𝓝 (q,fun _ => q)) := by
    filter_upwards [h₁] with ω hω
    have h₄ : Tendsto (fun k => ((h.balls w).field (R k) ω).1) atTop (𝓝 q) := hω none
    have h₅ : Tendsto (fun k => ((h.balls w).field (R k) ω).2) atTop (𝓝 (fun _ => q)) :=
      tendsto_pi_nhds.mpr fun j => hω (some j)
    exact h₄.prodMk_nhds h₅
  rw [← h.occupancy w,← (h.balls w).shell.occupancy (φ:=R)
    (x:=fun _ => (q,fun _ => q)) h₃]
  simp

variable {t b₁ : ℝ}

theorem empirical_profile (hd : 0 < d) (a : Anchor d l q) (hs : Scale d t)
    (hg : ∀ᶠ k in atTop, FieldEvent d (m k) (F k)) (ht : TreeShape b)
    (ha : CoverLimit N v c ν id) (h : Gibbs N ν l) :
    Homogeneous b v ν l ∨
      HasProfile d t (log l) (d*(ν {ω | ω v = true}).toReal)
        (power d (-2*(jointKappa 1000/10))) := by
  have h' := h.balls ht a.hl.le
  exact (root_profile hd a hs hg ha h').imp_left
    (homogeneous ha h' ht (hg.mono (fun _ hk => hk.2)) a.ref)

theorem empirical_rigidity (hd : 0 < d) (hL : 100000000 ≤ L d) (a : Anchor d l q)
    (hs : Scale d t) (hb : Turn d t b₁) (hact : l ≤ exp (b₁-power d (-(jointKappa 1000/10))))
    (hg : ∀ᶠ k in atTop, FieldEvent d (m k) (F k)) (ht : TreeShape b)
    (ha : CoverLimit N v c ν id) (h : Gibbs N ν l) :
    Homogeneous b v ν l := by
  rcases empirical_profile hd a hs hg ht ha h with hh|⟨x,hx,hb',hu,_⟩
  · exact hh
  have hk : 0 < jointKappa 1000/10 :=
    div_pos (jointKappa_range (by norm_num : (1:ℝ) ≤ 1000)).1 (by norm_num)
  exact False.elim (not_le.mpr (excludes hd hL hs hb hk
    ((log_le_iff_le_exp a.hl).mpr hact) hx.1 hb') hu)

end
end Transition.Field
#print axioms Transition.Field.homogeneous
#print axioms Transition.Field.empirical_profile
#print axioms Transition.Field.empirical_rigidity

