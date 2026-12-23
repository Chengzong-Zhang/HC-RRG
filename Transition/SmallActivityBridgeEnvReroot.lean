import Transition.GeometryVacancyFieldMarkovSide
import Transition.SmallActivityBridgeEnvUniform
import Transition.EmpiricalRegularTree
import Transition.SmallActivityBridgeEnvBroadcast
import Transition.SmallActivityBridgeEnvCoin
namespace Transition.Table.Env.Broadcast
noncomputable section
open Classical Finset Filter MeasureTheory SimpleGraph Function Band
open scoped ENNReal
set_option maxHeartbeats 1200000
variable {V : Type} {d : ℕ} {T : SimpleGraph V} {o u v w : V}
  {p q l : ℝ} {s : V → Bool}

variable [IsProbabilityMeasure (coin q)]
abbrev source (q : ℝ) [IsProbabilityMeasure (coin q)] (V : Type) :=
  Measure.infinitePi (fun _ : V => coin q)

def law (ht : T.IsTree) (o : V) (p q : ℝ) [IsProbabilityMeasure (coin q)] :=
  mix p ((source q V).map (spin ht o false)) ((source q V).map (spin ht o true))

theorem law_probability (ht : T.IsTree) (o : V) (hp : 0 ≤ p) (hu : p ≤ 1) :
    IsProbabilityMeasure (law ht o p q) := by
  letI (b : Bool) : IsProbabilityMeasure ((source q V).map (spin ht o b)) :=
    isProbabilityMeasure_map (spin_meas ht o b).aemeasurable
  exact mix_probability hp hu _ _

def mass (ht : T.IsTree) (o : V) (q : ℝ) [IsProbabilityMeasure (coin q)]
    (A : Set (V → Bool)) (b : Bool) := (source q V).real (spin ht o b ⁻¹' A)

theorem law_real (ht : T.IsTree) (o : V) (hp : 0 ≤ p) (hu : p ≤ 1)
    {A : Set (V → Bool)} (hA : MeasurableSet A) :
    (law ht o p q).real A = (1-p)*mass ht o q A false + p*mass ht o q A true := by
  letI (b : Bool) : IsProbabilityMeasure ((source q V).map (spin ht o b)) :=
    isProbabilityMeasure_map (spin_meas ht o b).aemeasurable
  rw [law,mix_real hp hu,measureReal_def ((source q V).map _),Measure.map_apply (spin_meas _ _ _) hA,
    measureReal_def ((source q V).map _),Measure.map_apply (spin_meas _ _ _) hA]
  rfl

def term (ht : T.IsTree) (o u : V) (q : ℝ) [IsProbabilityMeasure (coin q)]
    (A : Set (V → Bool)) (b c : Bool) :=
  (source q V).real (force u c ⁻¹' (spin ht o b ⁻¹' A))

theorem mass_split (ht : T.IsTree) (o u : V) (hq : 0 ≤ q) (hu : q ≤ 1)
    {A : Set (V → Bool)} (hA : MeasurableSet A) (b : Bool) :
    mass ht o q A b = (1-q)*term ht o u q A b false + q*term ht o u q A b true :=
  Broadcast.split hq hu u (spin_meas ht o b hA)

theorem term_rev (ht : T.IsTree) (h : T.Adj o u) (A : Set (V → Bool)) (b c : Bool) :
    term ht o u q A b c = term ht u o q A (c && !b) b := by
  unfold term
  apply congrArg (source q V).real
  ext s
  have he : spin ht o b (update s u c) = spin ht u (c && !b) (update s o b) := by
    rw [← root_free ht o _ b b,reroot ht h _ (c:=(c && !b)) (by
      rw [update_self];cases b <;> cases c <;> rfl)
      (by rw [update_of_ne h.ne.symm,update_self]),update_comm h.ne.symm,root_free]
  simp only [Set.mem_preimage,force,he]

theorem edge_expand (ht : T.IsTree) (h : T.Adj o u)
    (hp : 0 ≤ p) (hp' : p ≤ 1) (hq : 0 ≤ q) (hq' : q ≤ 1) (hx : (1-p)*q = p)
    {A : Set (V → Bool)} (hA : MeasurableSet A) :
    (law ht o p q).real A = (1-p)*(1-q)*term ht o u q A false false +
      p*term ht o u q A false true + p*term ht o u q A true false := by
  have he : term ht o u q A true true = term ht o u q A true false :=
    (term_rev ht h A true true).trans (term_rev ht h A true false).symm
  rw [law_real ht o hp hp' hA,mass_split ht o u hq hq' hA,
    mass_split ht o u hq hq' hA,he,mul_add (1-p),← mul_assoc (1-p) q,hx]
  ring

theorem law_adj (ht : T.IsTree) (h : T.Adj o u)
    (hp : 0 ≤ p) (hp' : p ≤ 1) (hq : 0 ≤ q) (hq' : q ≤ 1) (hx : (1-p)*q = p) :
    law ht o p q = law ht u p q := by
  letI := law_probability (q:=q) ht o hp hp'
  letI := law_probability (q:=q) ht u hp hp'
  ext A hA
  apply (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp
  change (law ht o p q).real A = (law ht u p q).real A
  rw [edge_expand ht h hp hp' hq hq' hx hA,edge_expand ht h.symm hp hp' hq hq' hx hA,
    term_rev ht h A false false,term_rev ht h A false true,term_rev ht h A true false]
  simp only [Bool.not_false,Bool.not_true,Bool.and_false,Bool.and_true]
  ring

theorem law_root (ht : T.IsTree) (o u : V)
    (hp : 0 ≤ p) (hp' : p ≤ 1) (hq : 0 ≤ q) (hq' : q ≤ 1) (hx : (1-p)*q = p) :
    law ht o p q = law ht u p q := by
  obtain ⟨P⟩ := ht.1 o u
  induction P with
  | nil => rfl
  | cons h P ih => exact (law_adj ht h hp hp' hq hq' hx).trans ih
theorem child (ht : T.IsTree) (h : T.Adj w u)
    (hq : 0 ≤ q) (hq' : q ≤ 1) (S : Finset V)
    (hs : ∀ z ∈ S, ∀ P : T.Walk u z, ¬(Walk.cons h P).IsPath)
    (y : ↑S → Bool) (b c : Bool) :
    mass ht w q {s | (∀ j : ↑S, s j = y j) ∧ s u = c} b =
      mass ht w q {s | ∀ j : ↑S, s j = y j} b *
        (if c then (if b then 0 else q) else 1-(if b then 0 else q)) := by
  let A := {s : V → Bool | ∀ j : ↑S, s j = y j}
  let D := {s : V → Bool | (∀ j : ↑S, s j = y j) ∧ s u = c}
  have hm : MeasurableSet D := by
    simp only [D,Set.setOf_and,Set.setOf_forall]
    exact (MeasurableSet.iInter fun j : ↑S => (measurable_pi_apply j.val) (measurableSet_singleton _)).inter
      ((measurable_pi_apply u) (measurableSet_singleton _))
  have ht' (a : Bool) : term ht w u q D b a =
      if (a && !b) = c then mass ht w q A b else 0 := by
    have he : force u a ⁻¹' (spin ht w b ⁻¹' D) =
        if (a && !b) = c then spin ht w b ⁻¹' A else ∅ := by
      ext s
      have hs' (j : ↑S) := side_free ht h (hs j j.property) s a b
      have hn : spin ht w b (force u a s) u = (a && !b) := by
        rw [spin_edge ht h];simp [force]
      change ((∀ j : ↑S, spin ht w b (force u a s) j = y j) ∧ spin ht w b (force u a s) u = c) ↔ _
      rw [hn]
      split <;> rename_i hh <;> simp [A,force,hs',hh]
    rw [term,he]
    split <;> simp [mass]
  rw [mass_split ht w u hq hq' hm,ht',ht']
  change _ = mass ht w q A b * _
  cases b <;> cases c <;> simp <;> ring

theorem markov (ht : T.IsTree) (o : V) (hp : 0 < p) (hp' : p < 1/2)
    (hq : 0 ≤ q) (hq' : q ≤ 1) (he : q = p/(1-p))
    (hx : p = l*(1-p)*(1-p/(1-p))^d) : TreeMarkovLaw T d (law ht o p q) l := by
  have hu : p ≤ 1 := by linarith
  have hratio : (1-p)*q = p := by rw [mul_comm];exact (eq_div_iff (by linarith : 1-p ≠ 0)).mp he
  refine ⟨p,hp,hp',hx,fun w => ?_⟩
  rw [law_root ht o w hp.le hu hq hq' hratio]
  constructor
  · change (law ht w p q).real {s | s w = true} = _
    have ho : MeasurableSet {s : V → Bool | s w = true} :=
      (show Measurable (fun s : V → Bool => s w) from measurable_pi_apply w) (measurableSet_singleton true)
    rw [law_real ht w hp.le hu ho]
    simp [mass,Set.preimage]
  intro u h S hw hs y c a
  let A := {s : V → Bool | ∀ j : ↑S, s j = y j}
  let D := {s : V → Bool | (∀ j : ↑S, s j = y j) ∧ s u = c}
  have hA : MeasurableSet A := by
    simp only [A,Set.setOf_forall]
    exact MeasurableSet.iInter fun j : ↑S => (measurable_pi_apply j.val) (measurableSet_singleton _)
  have hD : MeasurableSet D := hA.inter ((measurable_pi_apply u) (measurableSet_singleton _))
  have hz (b : Bool) (hb : b ≠ y ⟨w,hw⟩) : mass ht w q A b = 0 := by
    rw [mass,show spin ht w b ⁻¹' A = ∅ by
      ext s
      refine ⟨fun h => False.elim ?_,fun h => False.elim h⟩
      exact hb ((spin_root ht w b s).symm.trans (h ⟨w,hw⟩)),measureReal_empty]
  change (law ht w p q).real D = (law ht w p q).real A * _
  have hc (b : Bool) : mass ht w q D b = mass ht w q A b *
      (if c then (if b then 0 else q) else 1-(if b then 0 else q)) :=
    child ht h hq hq' S hs y b c
  rw [law_real ht w hp.le hu hD,law_real ht w hp.le hu hA,hc,hc]
  unfold a
  rw [← he]
  cases hy : y ⟨w,hw⟩ with
  | false => simp [hz true (by simp [hy]),mul_assoc]
  | true => simp [hz false (by simp [hy]),mul_assoc]

theorem exists_law (ht : T.IsTree) (hd : 0 < d) (hl : 0 < l) :
    ∃ μ : Measure (V → Bool), IsProbabilityMeasure μ ∧ TreeMarkovLaw T d μ l := by
  obtain ⟨p,hp⟩ := Transition.Field.reference_exists hd hl
  let q := p/(1-p)
  have hd' : 0 < 1-p := by linarith [hp.2.1]
  have hq : 0 ≤ q := (div_pos hp.1 hd').le
  have hu : q ≤ 1 := (div_le_one hd').mpr (by linarith [hp.2.1])
  letI := coin_prob hq hu
  let o := Classical.choice ht.1.nonempty
  exact ⟨law ht o p q,law_probability ht o hp.1.le (by linarith [hp.2.1]),
    markov ht o hp.1 hp.2.1 hq hu rfl (Transition.Field.reference_raw hl hp)⟩
end
end Transition.Table.Env.Broadcast
#print axioms Transition.Table.Env.Broadcast.exists_law