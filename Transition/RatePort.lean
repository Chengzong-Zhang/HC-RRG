import Transition.RateBandLocal
import Transition.EmpiricalNeighborhood

namespace Transition.Band
noncomputable section
open P8Hardcore Finset Filter Classical Empirical
variable {n d r : ℕ} {G : Graph n} {ports : Fin n → Fin d → Fin n}

def atPort (j : Fin d) (a : PortPattern d (r+1)) : PortPattern d r :=
  (fun u v => a.1 (.inr (j,u)) (.inr (j,v)),
   fun u v => a.2.1 (.inr (j,u)) (.inr (j,v)),
   fun u => a.2.2 (.inr (j,u)))

def factorStar (f : PortPattern d r → ℝ) (a : PortPattern d (r+1)) : Star d :=
  (f (restrictPorts r a), fun j => f (atPort j a))

theorem atPort_pattern (X : State G) (ports : Fin n → Fin d → Fin n) (i : Fin n) (j : Fin d) :
    atPort (r:=r) j (portPattern G ports (r+1) X i) =
      portPattern G ports r X (ports i j) := by
  rfl

structure Ports (G : Graph n) (ports : Fin n → Fin d → Fin n) : Prop where
  degree : ∀ i, (G.neighborSet i).ncard = d
  adj : ∀ i j, G.Adj i (ports i j)
  onto : ∀ i j, G.Adj i j → ∃ k, ports i k = j

theorem exists_ports (hG : ∀ i, (G.neighborSet i).ncard = d) :
    ∃ ports : Fin n → Fin d → Fin n, Ports G ports := by
  obtain ⟨p,h₁,h₂⟩ := regular_ports G hG
  exact ⟨p,hG,h₁,h₂⟩

theorem Ports.injective (h : Ports G ports) (i : Fin n) : Function.Injective (ports i) := by
  let f : Fin d → G.neighborSet i := fun j => ⟨ports i j,h.adj i j⟩
  have hf : Function.Bijective f := by
    apply (Fintype.bijective_iff_surjective_and_card _).mpr
    constructor
    · intro j
      obtain ⟨k,hk⟩ := h.onto i j.val j.property
      exact ⟨k,Subtype.ext hk⟩
    · rw [Fintype.card_fin,← Nat.card_eq_fintype_card,Set.Nat.card_coe_set_eq,h.degree]
  exact fun _ _ eq => hf.1 (Subtype.ext eq)

theorem Ports.sum (h : Ports G ports) (i : Fin n) (f : Fin n → ℝ) :
    (∑ j, f (ports i j)) = rateAdj G f i := by
  simp only [rateAdj,adjacencyEntry,ite_mul,one_mul,zero_mul,← sum_filter]
  apply sum_bij (fun j _ => ports i j)
  · exact fun j _ => mem_filter.mpr ⟨mem_univ _,h.adj _ _⟩
  · exact fun _ _ _ _ eq => h.injective i eq
  · intro j hj
    obtain ⟨k,hk⟩ := h.onto i j (mem_filter.mp hj).2
    exact ⟨k,mem_univ _,hk⟩
  · exact fun _ _ => rfl

theorem Ports.prod (h : Ports G ports) (i : Fin n) (f : Fin n → ℝ) :
    (∏ j, f (ports i j)) = ∏ j ∈ univ.filter (G.Adj i), f j := by
  apply prod_bij (fun j _ => ports i j)
  · exact fun j _ => mem_filter.mpr ⟨mem_univ _,h.adj _ _⟩
  · exact fun _ _ _ _ eq => h.injective i eq
  · intro j hj
    obtain ⟨k,hk⟩ := h.onto i j (mem_filter.mp hj).2
    exact ⟨k,mem_univ _,hk⟩
  · exact fun _ _ => rfl

theorem Ports.row (h : Ports G ports) (τ : ℝ) (p : Fin n → ℝ) (i : Fin n) :
    treeRow τ (p i,fun j => p (ports i j)) = graphRow G τ p i := by
  have h₁ := h.sum i (upper τ ∘ p)
  have h₂ := h.sum i (lower τ ∘ p)
  have h₃ := h.prod i (fun j => 1-upper τ (p j))
  simp only [Function.comp_apply] at h₁ h₂
  simp only [treeRow,graphRow,Vacancy.raw,Function.comp_apply,h₁,h₂,h₃,
    mem_filter,mem_univ,true_and,ite_not]

theorem Ports.mean (h : Ports G ports) (X : State G) (f : PortPattern d r → ℝ)
    (τ : ℝ) (F : Row → ℝ) :
    P8Hardcore.mean (empiricalPattern G ports X (r+1)) (F ∘ treeRow τ ∘ factorStar f) =
      rateAvg (F ∘ graphRow G τ (f ∘ portPattern G ports r X)) := by
  rw [empiricalPattern_mean]
  unfold rateAvg
  congr 1
  apply sum_congr rfl
  intro i _
  exact congrArg F (h.row τ (f ∘ portPattern G ports r X) i)

end
end Transition.Band
#print axioms Transition.Band.Ports.mean
