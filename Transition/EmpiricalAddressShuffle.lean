import Transition.EmpiricalAddressCover
import Mathlib.Logic.Equiv.Fin.Basic

namespace Transition.Empirical.Address

open Classical Finset Band P8Hardcore
noncomputable section

variable {q : ℕ}

def Children (q : ℕ) : Address q → Type
  | root => Fin (q + 1)
  | branch _ _ => Fin q

abbrev PermutationAt (q : ℕ) (v : Address q) := Equiv.Perm (Children q v)
abbrev Shuffle (q : ℕ) := ∀ v, PermutationAt q v

instance (v : Address q) : Fintype (Children q v) := by
  cases v <;> exact Fin.fintype _

instance (v : Address q) : Fintype (PermutationAt q v) := by
  classical
  unfold PermutationAt
  infer_instance

def shuffleTail (σ : Shuffle q) (i : Fin (q + 1)) : List (Fin q) → List (Fin q)
  | [] => []
  | j :: L => σ (branch i L) j :: shuffleTail σ i L

def shuffle (σ : Shuffle q) : Address q → Address q
  | root => root
  | branch i L => branch (σ root i) (shuffleTail σ i L)

private def fixParent (σ : Equiv.Perm (Fin q)) : Equiv.Perm (Fin (q + 1)) :=
  (finSuccEquiv q).trans ((Equiv.optionCongr σ).trans (finSuccEquiv q).symm)

private theorem fixParent_zero (σ : Equiv.Perm (Fin q)) : fixParent σ 0 = 0 := by
  simp [fixParent]

private theorem fixParent_succ (σ : Equiv.Perm (Fin q)) (i : Fin q) :
    fixParent σ i.succ = (σ i).succ := by
  simp [fixParent]

def shufflePorts (σ : Shuffle q) (v : Address q) : Equiv.Perm (Fin (q + 1)) :=
  match v with
  | root => σ root
  | branch i L => fixParent (σ (branch i L))

theorem shuffle_neighbor (σ : Shuffle q) (v : Address q) (j : Fin (q + 1)) :
    shuffle σ (neighbor v j) = neighbor (shuffle σ v) (shufflePorts σ v j) := by
  cases v with
  | root => rfl
  | branch i L =>
    cases L with
    | nil =>
      refine Fin.cases ?_ (fun j => ?_) j
      · simp [shuffle, shuffleTail, neighbor, shufflePorts, fixParent_zero]
      · simp [shuffle, shuffleTail, neighbor, shufflePorts, fixParent_succ] <;> rfl
    | cons a L =>
      refine Fin.cases ?_ (fun j => ?_) j
      · simp [shuffle, shuffleTail, neighbor, shufflePorts, fixParent_zero]
      · simp [shuffle, shuffleTail, neighbor, shufflePorts, fixParent_succ] <;> rfl

theorem shuffled_cover {n : ℕ} {G : Graph n} {ρ : Address q → Fin n}
    (hρ : Covers neighbor G ρ) (σ : Shuffle q) :
    Covers neighbor G (ρ ∘ shuffle σ) := by
  refine ⟨neighbor_injective, ?_, ?_, ?_⟩
  · intro v j k h
    simp only [Function.comp_apply, shuffle_neighbor] at h
    exact (shufflePorts σ v).injective (hρ.simple (shuffle σ v) h)
  · intro v j
    simpa only [Function.comp_apply, shuffle_neighbor] using
      hρ.adj (shuffle σ v) (shufflePorts σ v j)
  · intro v i h
    obtain ⟨j, hj⟩ := hρ.onto (shuffle σ v) i h
    refine ⟨(shufflePorts σ v).symm j, ?_⟩
    simpa only [Function.comp_apply, shuffle_neighbor, Equiv.apply_symm_apply] using hj

/-- All permutation coordinates read when evaluating a single address. -/
def shuffleSupport (i : Fin (q + 1)) : List (Fin q) → Finset (Address q)
  | [] => {root}
  | _ :: L => insert (branch i L) (shuffleSupport i L)

def shuffleRead : Address q → Finset (Address q)
  | root => ∅
  | branch i L => shuffleSupport i L

theorem shuffle_agrees {σ τ : Shuffle q} (v : Address q)
    (h : ∀ w ∈ shuffleRead v, σ w = τ w) : shuffle σ v = shuffle τ v := by
  cases v with
  | root => rfl
  | branch i L =>
    induction L with
    | nil => simp only [shuffle, shuffleTail, h root (mem_singleton_self _)]
    | cons j L ih =>
      have hg := ih (fun w hw => h w (mem_insert_of_mem hw))
      have he := h (branch i L) (mem_insert_self _ _)
      simp only [shuffle, shuffleTail] at hg ⊢
      obtain ⟨h₁, h₂⟩ := Address.branch.inj hg
      rw [he, h₁, h₂]

end
end Transition.Empirical.Address

#print axioms Transition.Empirical.Address.shuffled_cover
#print axioms Transition.Empirical.Address.shuffle_agrees
