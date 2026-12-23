import Transition.BranchTableHead
namespace Transition.EdgeTable
noncomputable section
open Classical Finset
variable {A C : Type} [Fintype A] [Fintype C]

abbrev Slots (T : C × C → ℕ) := Σ c, Fin (T c)
def step (i j : C) (k : ℕ) := if i = j then (if k%2=0 then k+1 else k-1) else k

variable (T : C × C → ℕ)
    (hs : ∀ i j, T (i,j) = T (j,i)) (he : ∀ i, Even (T (i,i)))
include he hs in
theorem step_lt (i j : C) (k : Fin (T (i,j))) :
    step i j k.val < T (j,i) := by
  rw [← hs i j]
  by_cases h : i = j
  · subst j
    obtain ⟨m,hm⟩ := he i
    unfold step
    rw [if_pos rfl]
    split <;> omega
  simpa [step,h] using k.isLt

def dual (hs : ∀ i j, T (i,j) = T (j,i)) (he : ∀ i, Even (T (i,i))) :
    Slots T → Slots T
  | ⟨(i,j),k⟩ => ⟨(j,i),⟨step i j k.val,step_lt T hs he i j k⟩⟩

include hs he in
theorem dual_inv : Function.Involutive (dual T hs he) := by
  rintro ⟨⟨i,j⟩,k⟩
  simp only [dual]
  refine Sigma.ext rfl ?_
  apply heq_of_eq
  apply Fin.ext
  change step j i (step i j k.val) = k.val
  by_cases h : i = j
  · subst j
    simp only [step,if_true]
    split_ifs <;> omega
  simp [step,h,Ne.symm h]

def index (x : Slots T) := x.2.val
def slotColor (x : Slots T) := x.1.1

include hs he in
theorem dual_ne (x : Slots T) : dual T hs he x ≠ x := by
  obtain ⟨⟨i,j⟩,k⟩ := x
  intro h
  have h₁ : j = i := congrArg (slotColor T) h
  subst j
  have h₂ : step i i k.val = k.val := congrArg (index T) h
  simp only [step,if_true] at h₂
  split at h₂ <;> omega

theorem slot_counts : colorCount (@Sigma.fst _ (fun c => Fin (T c))) = T := by
  funext c
  rw [as_sum,Fintype.sum_sigma]
  rw [sum_eq_single c]
  · simp
  · intro b _ h
    simp [h]
  simp

theorem marginal (g : A → C × C) (i : C) :
    colorCount (fun x => (g x).1) i = ∑ j, colorCount g (i,j) := by
  simp_rw [as_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro a _
  generalize g a = z
  obtain ⟨u,v⟩ := z
  rw [sum_eq_single v]
  · by_cases h : u = i
    · subst u
      simp
    · rw [if_neg h, if_neg (fun he => h (congrArg Prod.fst he))]
  · intro j _ hj
    exact if_neg (fun h => hj (congrArg Prod.snd h).symm)
  · simp

theorem slot_rows (i : C) : colorCount (slotColor T) i = ∑ j, T (i,j) := by
  have h := marginal (@Sigma.fst _ (fun c => Fin (T c))) i
  rw [slot_counts] at h
  exact h

variable (f : A → C)
theorem realize_table (h₁ : ∀ i j, T (i,j) = T (j,i))
    (h₂ : ∀ i, Even (T (i,i))) (h₃ : ∀ i, ∑ j, T (i,j) = colorCount f i) :
    ∃ p : Match A, colorCount (label f p) = T := by
  have hm (i : C) : colorCount f i = colorCount (slotColor T) i := by rw [slot_rows,h₃]
  let E (i : C) : {a // f a = i} ≃ {x // slotColor T x = i} := Fintype.equivOfCardEq (hm i)
  let e : A ≃ Slots T := (Equiv.sigmaFiberEquiv f).symm.trans
    ((Equiv.sigmaCongrRight E).trans (Equiv.sigmaFiberEquiv (slotColor T)))
  have hg (a) : slotColor T (e a) = f a := (E (f a) ⟨a,rfl⟩).property
  let g := fun a => e.symm (dual T h₁ h₂ (e a))
  have hgf : Function.Involutive g := by
    intro a
    simp only [g,Equiv.apply_symm_apply,dual_inv T h₁ h₂ (e a),Equiv.symm_apply_apply]
  let p : Match A := ⟨⟨g,g,hgf,hgf⟩,hgf,fun a ha => dual_ne T h₁ h₂ (e a)
    (by have h : g a = a := ha; exact (e.symm_apply_eq.mp h))⟩
  have hh (a) : label f p a = (e a).1 := by
    change (f a,f (e.symm (dual T h₁ h₂ (e a)))) = (e a).1
    rw [← hg a,← hg (e.symm _),e.apply_symm_apply]
    generalize e a = x
    obtain ⟨⟨i,j⟩,k⟩ := x
    rfl
  refine ⟨p,?_⟩
  funext c
  have ht := congrFun (slot_counts T) c
  rw [as_sum] at ht ⊢
  exact (Fintype.sum_equiv e _ _ (fun a => by rw [hh])).trans ht

end
end Transition.EdgeTable
#print axioms Transition.EdgeTable.realize_table

