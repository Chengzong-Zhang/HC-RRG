import Transition.SmallActivityBridgeEvents
namespace Transition.TreeLaw
open Classical P8Hardcore Finset SimpleGraph Filter MeasureTheory
open scoped Topology
noncomputable section
set_option maxHeartbeats 1000000
variable {V : Type} {d : ℕ} {T : SimpleGraph V} {l : ℝ}
  {μ ν : Measure (V → Bool)}

theorem marginals_equal (hl : 0 ≤ l) (hμ : TreeMarkovLaw T d μ l)
    (hν : TreeMarkovLaw T d ν l) (w : V) :
    μ.real {ω | ω w = true} = ν.real {ω | ω w = true} := by
  obtain ⟨q,hq,hq',hqe,hm⟩ := hμ
  obtain ⟨p,hp,hp',hpe,hn⟩ := hν
  exact (hm w).1.trans ((fixed_unique hl hq hq' hqe hp hp' hpe).trans (hn w).1.symm)

theorem step_equal (hl : 0 ≤ l) (hμ : TreeMarkovLaw T d μ l)
    (hν : TreeMarkovLaw T d ν l) {w u : V} (ha : T.Adj w u) {S : Finset V} (hw : w ∈ S)
    (hs : ∀ z ∈ S, ∀ p : T.Walk u z, ¬(Walk.cons ha p).IsPath) (x : V → Bool)
    (he : μ.real (event S x) = ν.real (event S x)) :
    μ.real (event (insert u S) x) = ν.real (event (insert u S) x) := by
  obtain ⟨q,hq,hq',hqe,hm⟩ := hμ
  obtain ⟨p,hp,hp',hpe,hn⟩ := hν
  have h := fixed_unique hl hq hq' hqe hp hp' hpe
  subst p
  rw [event_insert]
  have h₁ := (hm w).2 u ha S hw hs (fun j => x j) (x u)
  have h₂ := (hn w).2 u ha S hw hs (fun j => x j) (x u)
  exact h₁.trans ((congrArg (· * _) he).trans h₂.symm)

variable [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]

theorem singleton_equal (hl : 0 ≤ l) (hμ : TreeMarkovLaw T d μ l)
    (hν : TreeMarkovLaw T d ν l) (u : V) (x : V → Bool) :
    μ.real (event {u} x) = ν.real (event {u} x) := by
  have he := marginals_equal hl hμ hν u
  cases h : x u with
  | true =>
    rw [show event {u} x = {ω | ω u = true} by ext; simp [event,Subtype.forall,h]]
    exact he
  | false =>
    have hm : MeasurableSet {ω : V → Bool | ω u = true} :=
      (measurable_pi_apply u) (measurableSet_singleton _)
    rw [show event {u} x = {ω | ω u = true}ᶜ by ext; simp [event,Subtype.forall,h],
      measureReal_compl hm,measureReal_compl hm,he,measureReal_univ_eq_one,measureReal_univ_eq_one]

theorem remove_leaf (ht : T.IsTree) (hl : 0 ≤ l) (hμ : TreeMarkovLaw T d μ l)
    (hν : TreeMarkovLaw T d ν l) (o u : V) (hn : u ≠ o) (S : Finset V) (hu : u ∈ S)
    (hmax : ∀ v ∈ S, depth ht o v ≤ depth ht o u)
    (ih : ∀ A : Finset V, (∑ v ∈ A, depth ht o v) < ∑ v ∈ S, depth ht o v →
      ∀ x, μ.real (event A x) = ν.real (event A x)) (x : V → Bool) :
    μ.real (event S x) = ν.real (event S x) := by
  obtain ⟨w,ha,hw,hside⟩ := leaf_side ht o u hn
  let A := S.erase u
  have he : insert u A = S := insert_erase hu
  have hr : (∑ v ∈ S, depth ht o v) = (∑ v ∈ A, depth ht o v) + depth ht o u :=
    (sum_erase_add _ _ hu).symm
  have hs (v) (hv : v ∈ A) := hside v (mem_erase.mp hv).1 (hmax v (mem_erase.mp hv).2)
  by_cases h : w ∈ A
  · rw [← he]
    exact step_equal hl hμ hν ha h hs x (ih A (by rw [hr];omega) _)
  have hws : w ∉ S := fun h' => h (mem_erase.mpr ⟨ha.ne,h'⟩)
  have hA : (∑ v ∈ insert w A, depth ht o v) < ∑ v ∈ S, depth ht o v := by
    rw [sum_insert h,hr]
    omega
  have h' (v) (hv : v ∈ insert w A) : ∀ p : T.Walk u v, ¬(Walk.cons ha p).IsPath := by
    rcases mem_insert.mp hv with rfl|hh
    · exact hside _ ha.ne hw.le
    exact hs v hh
  have hu' (y : V → Bool) :
      μ.real (event (insert w S) y) = ν.real (event (insert w S) y) := by
    rw [← he,insert_comm]
    exact step_equal hl hμ hν ha (mem_insert_self _ _) h' y (ih _ hA y)
  rw [event_split (μ:=μ) S w x hws,event_split (μ:=ν) S w x hws,hu',hu']

end
end Transition.TreeLaw
#print axioms Transition.TreeLaw.remove_leaf