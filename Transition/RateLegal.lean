import Transition.RateRealBalls

namespace Transition.Band
noncomputable section
open Finset Classical MeasureTheory
variable {V : Type} {d : ℕ} {N : V → Fin d → V} {l : ℝ}

/-- Apply a completion on S, keeping every exterior spin fixed. -/
def plug (S : Finset V) (s : V → Bool) (x : ↑S → Bool) (i : V) :=
  if h : i ∈ S then x ⟨i,h⟩ else s i

def legal (N : V → Fin d → V) (S : Finset V) (s : V → Bool) :=
  ∀ v ∈ S, ∀ i, ¬(s v = true ∧ s (N v i) = true)

def legalWeight (N : V → Fin d → V) (l : ℝ) (S : Finset V) (s : V → Bool) :=
  if legal N S s then l^(S.filter (fun v => s v = true)).card else 0

def spec (N : V → Fin d → V) (l : ℝ) (S : Finset V) (s : V → Bool) (x : ↑S → Bool) :=
  legalWeight N l S (plug S s x)/(∑ y, legalWeight N l S (plug S s y))

/-- The finite-set DLR definition. Conditional probabilities of all interior
spin assignments given the exterior are proportional to λ^|X| on legal
completions. Test functions are bounded exterior functions. -/
def Gibbs (N : V → Fin d → V) (ν : Measure (V → Bool)) (l : ℝ) :=
  ∀ S : Finset V,
    (∀ x, Measurable[outside S] (fun s => spec N l S s x)) ∧
    ∀ (F : (↑S → Bool) → ℝ) (g : (V → Bool) → ℝ),
      Measurable[outside S] g → (∀ s, 0 ≤ g s ∧ g s ≤ 1) →
      (∫ s, (∑ x, spec N l S s x*F x)*g s ∂ν) = ∫ s, F (readSpin S s)*g s ∂ν

def compatible (x y : Bool) : ℝ := if x = true ∧ y = true then 0 else 1

def factor (N : V → Fin d → V) (l : ℝ) (s : V → Bool) (v : V) :=
  (if s v then l else 1) * ∏ i, compatible (s v) (s (N v i))

theorem legal_factor (N : V → Fin d → V) (l : ℝ) (S : Finset V) (s : V → Bool) :
    legalWeight N l S s = ∏ v ∈ S, factor N l s v := by
  unfold legalWeight factor
  split
  · rename_i h
    have hh (v : V) (hv : v ∈ S) : (∏ i, compatible (s v) (s (N v i))) = 1 :=
      prod_eq_one fun i _ => if_neg (h v hv i)
    rw [prod_mul_distrib,prod_eq_one hh,mul_one,← prod_filter,prod_const]
  · rename_i h
    unfold legal at h
    push_neg at h
    obtain ⟨v,hv,i,hi⟩ := h
    symm
    apply prod_eq_zero hv
    rw [prod_eq_zero (mem_univ i) (if_pos hi : compatible (s v) (s (N v i)) = 0),mul_zero]

variable {A : Type} [Fintype A]

def edgeMass (b : Branch A) (p : Bool) (x : A) := if p then b.vacant x else b.weight x

theorem edge_weight (b : Branch A) (p : Bool) (x : A) :
    edgeMass b p x = compatible p (b.occupied x)*b.weight x := by
  cases p <;> simp [edgeMass,Branch.vacant,compatible,ite_mul]

theorem attach_edge (b : Fin d → Branch A) (p : Bool) (x : Fin d → A) :
    attach l b (p,x) = (if p then l else 1) * ∏ j, edgeMass (b j) p (x j) := by
  cases p <;> simp [attach,edgeMass]

theorem Forward.compat (a : Forward N) (s : V → Bool) (v : V) (i : Fin d) :
    compatible (s v) (s (N v i))*
      (∏ j, compatible (s (N v i)) (s (N (N v i) (a.next v i j)))) =
    compatible (s v) (s (N v i))*(∏ j, compatible (s (N v i)) (s (N (N v i) j))) := by
  by_cases hh : s v = true ∧ s (N v i) = true
  · rw [show compatible (s v) (s (N v i)) = 0 from if_pos hh,zero_mul,zero_mul]
  congr 1
  let f := fun j => compatible (s (N v i)) (s (N (N v i) j))
  have hf : (∏ j, f j) = ∏ j ∈ univ.filter (fun j => N (N v i) j ≠ v), f j := by
    symm
    refine prod_subset (filter_subset _ _) ?_
    intro j hj hj'
    have he : N (N v i) j = v := by simpa [hj] using hj'
    unfold f
    rw [he]
    exact if_neg (fun h => hh h.symm)
  rw [show (∏ j, compatible (s (N v i)) (s (N (N v i) j))) = _ from hf]
  apply prod_bij (fun j _ => a.next v i j)
  · exact fun j _ => mem_filter.mpr ⟨mem_univ _,a.away _ _ _⟩
  · exact fun _ _ _ _ h => a.inj _ _ h
  · intro j hj
    obtain ⟨k,hk⟩ := a.onto v i j (mem_filter.mp hj).2
    exact ⟨k,mem_univ _,hk⟩
  · exact fun _ _ => rfl

end
end Transition.Band
#print axioms Transition.Band.legal_factor
#print axioms Transition.Band.Forward.compat
