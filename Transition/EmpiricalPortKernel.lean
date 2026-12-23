import Transition.EmpiricalNeighborhood

namespace Transition.Empirical
open P8Hardcore Finset Filter Part Small
open scoped Topology
noncomputable section
open Classical
attribute [local instance high] Small.stateFintype

def rootWord (d : ℕ) : (r : ℕ) → PortWord d r
  | 0 => ()
  | r+1 => previousWord (rootWord d r)

@[simp] theorem rootWord_endpoint {n d : ℕ} (ports : Fin n → Fin d → Fin n)
    (r : ℕ) (i : Fin n) : portEndpoint ports r i (rootWord d r) = i := by
  induction r with
  | zero => rfl
  | succ r hr => exact hr

def rootClear {d r : ℕ} (a : PortPattern d r) : PortPattern d r :=
  (a.1, a.2.1, fun w => if a.1 w (rootWord d r) then false else a.2.2 w)

def rootFree {d r : ℕ} (a : PortPattern d r) : Bool :=
  decide (∀ w, a.2.1 (rootWord d r) w = true → a.2.2 w = false)

def rootFill {d r : ℕ} (a : PortPattern d r) : PortPattern d r :=
  (a.1, a.2.1, fun w => if a.1 w (rootWord d r) then rootFree a else a.2.2 w)

def rootUpdate {d r : ℕ} (z : ℝ) (ψ : PortPattern d r → ℝ) (a : PortPattern d r) :=
  (1-z/(1+z))*ψ (rootClear a) + z/(1+z)*ψ (rootFill a)

variable {n d : ℕ} (G : Graph n) (ports : Fin n → Fin d → Fin n)

theorem rootClear_real (r : ℕ) (X : State G) (i : Fin n) :
    rootClear (portPattern G ports r X i) = portPattern G ports r (eraseState G X i) i := by
  apply Prod.ext
  · rfl
  apply Prod.ext
  · rfl
  funext w
  let v := portEndpoint ports r i w
  change (if decide (v = portEndpoint ports r i (rootWord d r)) then false
      else decide (v ∈ X.val)) = decide (v ∈ (eraseState G X i).val)
  rw [rootWord_endpoint]
  by_cases h : v = i
  · simp [h, eraseState]
  · simp only [h, decide_false, Bool.false_eq_true, if_false]
    exact Bool.eq_iff_iff.mpr (by simpa only [decide_eq_true_eq] using
      (eraseState_mem_of_ne G X h).symm)

theorem rootFree_real (r : ℕ) (X : State G) (i : Fin n)
    (hports : ∀ j, G.Adj i j → ∃ p, ports i p = j) :
    rootFree (portPattern G ports (r+1) X i) = true ↔ Available G (eraseState G X i) i := by
  simp only [rootFree, portPattern, rootWord_endpoint, decide_eq_true_eq, decide_eq_false_iff_not]
  rw [available_after_clear]
  constructor
  · intro h j hj hX
    obtain ⟨p,hp⟩ := hports j hj
    have he : portEndpoint ports (r+1) i (Sum.inr (p,rootWord d r)) = j :=
      (rootWord_endpoint ports r (ports i p)).trans hp
    exact h _ (he.symm ▸ hj) (he.symm ▸ hX)
  · exact fun h w ha => h _ ha

theorem rootFill_real (r : ℕ) (X : State G) (i : Fin n)
    (hports : ∀ j, G.Adj i j → ∃ p, ports i p = j) :
    rootFill (portPattern G ports (r+1) X i) =
      portPattern G ports (r+1) (occupyIfAvailable G X i) i := by
  apply Prod.ext
  · rfl
  apply Prod.ext
  · rfl
  funext w
  let v := portEndpoint ports (r+1) i w
  change (if decide (v = portEndpoint ports (r+1) i (rootWord d (r+1))) then
      rootFree (portPattern G ports (r+1) X i) else decide (v ∈ X.val)) =
    decide (v ∈ (occupyIfAvailable G X i).val)
  rw [rootWord_endpoint]
  by_cases h : v = i
  · have hdec : decide (i = i) = true := by simp
    rw [h, if_pos hdec]
    apply Bool.eq_iff_iff.mpr
    rw [decide_eq_true_eq, occupyIfAvailable_mem]
    exact rootFree_real G ports r X i hports
  · simp only [h, decide_false, Bool.false_eq_true, if_false]
    exact Bool.eq_iff_iff.mpr (by simpa only [decide_eq_true_eq] using
      (occupyIfAvailable_mem_of_ne G X h).symm)

theorem port_rootUpdate_real {z : ℝ} (hz : 0 < z) (r : ℕ)
    (X : State G) (i : Fin n) (hports : ∀ j, G.Adj i j → ∃ p, ports i p = j)
    (ψ : PortPattern d (r+1) → ℝ) :
    rootUpdate z ψ (portPattern G ports (r+1) X i) =
      step (siteKernel G (fun _ => z) i) (fun Y => ψ (portPattern G ports (r+1) Y i)) X := by
  rw [rootUpdate, rootClear_real, rootFill_real G ports r X i hports, site_step_eq_common_coin G z hz]

end
end Transition.Empirical

#print axioms Transition.Empirical.port_rootUpdate_real
