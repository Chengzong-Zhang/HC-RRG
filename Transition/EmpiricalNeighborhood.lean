import Transition.EmpiricalMarginals
import Transition.EmpiricalTest

namespace Transition.Empirical
open P8Hardcore Finset Filter Part
open scoped Topology
noncomputable section
open Classical

/-- Finite addresses for the paths of length at most the specified radius.
The left summand retains the addresses at the preceding radius. -/
def PortWord (d : ℕ) : ℕ → Type
  | 0 => Unit
  | r+1 => PortWord d r ⊕ (Fin d × PortWord d r)

instance portWordFintype (d : ℕ) : (r : ℕ) → Fintype (PortWord d r)
  | 0 => inferInstanceAs (Fintype Unit)
  | r+1 =>
    letI := portWordFintype d r
    inferInstanceAs (Fintype (PortWord d r ⊕ (Fin d × PortWord d r)))

abbrev PortPattern (d r : ℕ) :=
  (PortWord d r → PortWord d r → Bool) ×
    (PortWord d r → PortWord d r → Bool) × (PortWord d r → Bool)

def previousWord {d r : ℕ} (w : PortWord d r) : PortWord d (r+1) := Sum.inl w

def restrictPorts {d : ℕ} (r : ℕ) (p : PortPattern d (r+1)) : PortPattern d r :=
  (fun u v => p.1 (previousWord u) (previousWord v),
   fun u v => p.2.1 (previousWord u) (previousWord v),
   fun u => p.2.2 (previousWord u))

variable {n d : ℕ}

theorem regular_ports (G : Graph n) (hG : ∀ i, (G.neighborSet i).ncard = d) :
    ∃ ports : Fin n → Fin d → Fin n,
      (∀ i p, G.Adj i (ports i p)) ∧ (∀ i j, G.Adj i j → ∃ p, ports i p = j) := by
  let e (i : Fin n) : G.neighborSet i ≃ Fin d := Fintype.equivFinOfCardEq (by
    rw [← Nat.card_eq_fintype_card, Set.Nat.card_coe_set_eq, hG i])
  refine ⟨fun i p => ((e i).symm p).val, fun i p => ((e i).symm p).property, ?_⟩
  intro i j hij
  exact ⟨e i ⟨j,hij⟩, congrArg Subtype.val ((e i).symm_apply_apply ⟨j,hij⟩)⟩

def portEndpoint (ports : Fin n → Fin d → Fin n) :
    (r : ℕ) → Fin n → PortWord d r → Fin n
  | 0, i, _ => i
  | r+1, i, Sum.inl w => portEndpoint ports r i w
  | r+1, i, Sum.inr (p,w) => portEndpoint ports r (ports i p) w

theorem portEndpoint_close (G : Graph n) (ports : Fin n → Fin d → Fin n)
    (hports : ∀ i p, G.Adj i (ports i p)) :
    ∀ r i w, Close G r i (portEndpoint ports r i w) := by
  intro r
  induction r with
  | zero =>
    intro i w
    exact close_refl
  | succ r ih =>
    intro i w
    cases w with
    | inl w =>
      exact (ih i w).mono (Nat.le_succ _)
    | inr pw =>
      obtain ⟨p,w⟩ := pw
      obtain ⟨q,hq⟩ := ih (ports i p) w
      refine ⟨.cons (hports i p) q, ?_⟩
      exact Nat.succ_le_succ hq

/-- At each radius the addresses cover the entire real graph ball. The
equality and adjacency bits therefore recover its induced graph. -/
theorem portEndpoint_covers (G : Graph n) (ports : Fin n → Fin d → Fin n)
    (hports : ∀ i j, G.Adj i j → ∃ p, ports i p = j) :
    ∀ r i j, Close G r i j → ∃ w, portEndpoint ports r i w = j := by
  intro r
  induction r with
  | zero =>
    intro i j h
    obtain ⟨q,hq⟩ := h
    cases q with
    | nil => exact ⟨(),rfl⟩
    | cons _ q => simp at hq
  | succ r ih =>
    intro i j h
    obtain ⟨q,hq⟩ := h
    cases q with
    | nil =>
      obtain ⟨w,hw⟩ := ih i i close_refl
      exact ⟨previousWord w,hw⟩
    | @cons i v j hi q =>
      obtain ⟨p,hp⟩ := hports i v hi
      have hq' : q.length ≤ r := Nat.succ_le_succ_iff.mp hq
      obtain ⟨w,hw⟩ := ih v j ⟨q,hq'⟩
      refine ⟨Sum.inr (p,w),?_⟩
      change portEndpoint ports r (ports i p) w = j
      rwa [hp]

/-- The equivalence relation records repeated vertices reached by different
paths, the second coordinate records all induced edges, and the third the spins. -/
def portPattern (G : Graph n) (ports : Fin n → Fin d → Fin n)
    (r : ℕ) (X : State G) (i : Fin n) : PortPattern d r :=
  let v := portEndpoint ports r i
  (fun a b => decide (v a = v b), fun a b => decide (G.Adj (v a) (v b)),
    fun a => decide (v a ∈ X.val))

theorem restrict_portPattern (G : Graph n) (ports : Fin n → Fin d → Fin n)
    (r : ℕ) (X : State G) (i : Fin n) :
    restrictPorts r (portPattern G ports (r+1) X i) = portPattern G ports r X i := rfl

theorem port_test_isLocal (G : Graph n) (ports : Fin n → Fin d → Fin n)
    (hports : ∀ i p, G.Adj i (ports i p)) (r : ℕ) (ψ : PortPattern d r → ℝ) :
    IsLocalTest G r (fun i X => ψ (portPattern G ports r X i)) := by
  intro i X Y hXY
  apply congrArg ψ
  apply Prod.ext
  · rfl
  apply Prod.ext
  · rfl
  funext a
  exact Bool.eq_iff_iff.mpr (by
    simpa only [portPattern,decide_eq_true_eq] using hXY _ (portEndpoint_close G ports hports r i a))

def empiricalPattern (G : Graph n) (ports : Fin n → Fin d → Fin n)
    (X : State G) (r : ℕ) (a : PortPattern d r) : ℝ :=
  (∑ i : Fin n, if portPattern G ports r X i = a then (1:ℝ) else 0) / n

theorem empiricalPattern_mean (G : Graph n) (ports : Fin n → Fin d → Fin n)
    (X : State G) (r : ℕ) (ψ : PortPattern d r → ℝ) :
    mean (empiricalPattern G ports X r) ψ =
      (∑ i : Fin n, ψ (portPattern G ports r X i)) / n := by
  unfold mean empiricalPattern
  simp only [div_mul_eq_mul_div, ← sum_div, sum_mul]
  rw [sum_comm]
  congr 1
  refine sum_congr rfl fun i _ => ?_
  simp [ite_mul]

theorem empiricalPattern_consistent (G : Graph n) (hn : 0 < n)
    (ports : Fin n → Fin d → Fin n) (X : State G) :
    ConsistentMarginals (restrictPorts (d := d)) (empiricalPattern G ports X) := by
  have hn' : (n:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  constructor
  · intro r
    refine ⟨fun a => div_nonneg (sum_nonneg fun _ _ => by split <;> norm_num)
      (Nat.cast_nonneg n), ?_⟩
    unfold empiricalPattern
    rw [← sum_div, sum_comm]
    simp [hn']
  · intro r a
    unfold empiricalPattern
    rw [← sum_div, sum_comm]
    apply congrArg (· / (n:ℝ))
    refine sum_congr rfl fun i _ => ?_
    simp [restrict_portPattern]

theorem empirical_pattern_subsequence {n : ℕ → ℕ} (hn : ∀ i, 0 < n i)
    (G : ∀ i, Graph (n i)) (ports : ∀ i, Fin (n i) → Fin d → Fin (n i))
    (X : ∀ i, State (G i)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ q : ∀ r, PortPattern d r → ℝ,
      Tendsto ((fun i => empiricalPattern (G i) (ports i) (X i)) ∘ φ) atTop (𝓝 q) ∧
      ConsistentMarginals (restrictPorts (d := d)) q :=
  marginal_subsequence restrictPorts _
    (fun i => empiricalPattern_consistent (G i) (hn i) (ports i) (X i))

end
end Transition.Empirical

#print axioms Transition.Empirical.empirical_pattern_subsequence
