import Transition.RatePort
import Transition.RateBranch

namespace Transition.Band
noncomputable section
open P8Hardcore Real Finset Classical Filter
variable {V : Type} {n d : ℕ} {G : Graph n} {l : ℝ}

/-- A local covering, with no restriction on identifications across different
stars. In particular the choices may differ after visiting a vertex twice. -/
structure Covers (N : V → Fin d → V) (G : Graph n) (proj : V → Fin n) : Prop where
  injective : ∀ v, Function.Injective (N v)
  simple : ∀ v, Function.Injective (fun j => proj (N v j))
  adj : ∀ v j, G.Adj (proj v) (proj (N v j))
  onto : ∀ v i, G.Adj (proj v) i → ∃ j, proj (N v j) = i

def treeMsg (N : V → Fin d → V) (s : V → Bool) (l : ℝ) : ℕ → V → V → ℝ
  | 0, i, _ => if s i then 1 else 0
  | k+1, i, p => bp l (fun j => if N i j = p then 0 else treeMsg N s l k (N i j) i)

def graphMsg (G : Graph n) (s : Fin n → Bool) (l : ℝ) : ℕ → Fin n → Fin n → ℝ
  | 0, i, _ => if s i then 1 else 0
  | k+1, i, p =>
    let a := l*∏ j ∈ univ.filter (G.Adj i), (1-(if j = p then 0 else graphMsg G s l k j i))
    a/(1+a)

def rootMsg (N : V → Fin d → V) (s : V → Bool) (l : ℝ) (k : ℕ) (i : V) :=
  bp l (fun j => treeMsg N s l k (N i j) i)

def fieldMsg (G : Graph n) (s : Fin n → Bool) (l : ℝ) (k : ℕ) (i : Fin n) :=
  graphMsg G s l (k+1) i i

def msgStar (N : V → Fin d → V) (v : V) (s : V → Bool) (l : ℝ) (k : ℕ) : Star d :=
  (rootMsg N s l k v,fun i => rootMsg N s l k (N v i))

variable {N : V → Fin d → V} {proj : V → Fin n}

theorem Covers.prod (h : Covers N G proj) (v : V) (f : Fin n → ℝ) :
    (∏ j, f (proj (N v j))) = ∏ i ∈ univ.filter (G.Adj (proj v)), f i := by
  apply prod_bij (fun j _ => proj (N v j))
  · exact fun j _ => mem_filter.mpr ⟨mem_univ _,h.adj _ _⟩
  · exact fun _ _ _ _ eq => h.simple v eq
  · intro j hj
    obtain ⟨k,hk⟩ := h.onto v j (mem_filter.mp hj).2
    exact ⟨k,mem_univ _,hk⟩
  · exact fun _ _ => rfl

theorem Covers.sum (h : Covers N G proj) (v : V) (f : Fin n → ℝ) :
    (∑ j, f (proj (N v j))) = rateAdj G f (proj v) := by
  simp only [rateAdj,adjacencyEntry,ite_mul,one_mul,zero_mul,← sum_filter]
  apply sum_bij (fun j _ => proj (N v j))
  · exact fun j _ => mem_filter.mpr ⟨mem_univ _,h.adj _ _⟩
  · exact fun _ _ _ _ eq => h.simple v eq
  · intro j hj
    obtain ⟨k,hk⟩ := h.onto v j (mem_filter.mp hj).2
    exact ⟨k,mem_univ _,hk⟩
  · exact fun _ _ => rfl

theorem Covers.msg (h : Covers N G proj) (rev : ∀ v j, ∃ k, N (N v j) k = v)
    (s : Fin n → Bool) (l : ℝ) (k : ℕ) (v : V) (j : Fin d) :
    treeMsg N (s ∘ proj) l k (N v j) v = graphMsg G s l k (proj (N v j)) (proj v) := by
  induction k generalizing v j with
  | zero => simp [treeMsg,graphMsg]
  | succ k ih =>
    have hi (a : Fin d) : proj (N (N v j) a) = proj v ↔ N (N v j) a = v := by
      obtain ⟨b,hb⟩ := rev v j
      refine ⟨fun ha => ?_,congrArg proj⟩
      have he : a = b := h.simple (N v j) (ha.trans (congrArg proj hb).symm)
      exact (congrArg (N (N v j)) he).trans hb
    rw [treeMsg,graphMsg,bp,← h.prod]
    simp only [ih,hi]

theorem Covers.root (h : Covers N G proj) (rev : ∀ v j, ∃ k, N (N v j) k = v)
    (s : Fin n → Bool) (l : ℝ) (k : ℕ) (v : V) :
    rootMsg N (s ∘ proj) l k v = fieldMsg G s l k (proj v) := by
  unfold rootMsg fieldMsg bp
  rw [graphMsg,← h.prod]
  have he (j : Fin d) : proj (N v j) ≠ proj v := (h.adj v j).ne.symm
  simp only [h.msg rev,he,if_false]

theorem Covers.row (h : Covers N G proj) (rev : ∀ v j, ∃ k, N (N v j) k = v)
    (s : Fin n → Bool) (l τ : ℝ) (k : ℕ) (v : V) :
    treeRow τ (msgStar N v (s ∘ proj) l k) =
      graphRow G τ (fieldMsg G s l k) (proj v) := by
  let p := fieldMsg G s l k
  have h₁ := h.sum v (upper τ ∘ p)
  have h₂ := h.sum v (lower τ ∘ p)
  have h₃ := h.prod v (fun j => 1-upper τ (p j))
  unfold p at h₁ h₂ h₃
  simp only [Function.comp_apply] at h₁ h₂
  simp only [treeRow,msgStar,graphRow,Vacancy.raw,Function.comp_apply,h.root rev,h₁,h₂,h₃,
    mem_filter,mem_univ,true_and,ite_not]

end
end Transition.Band
#print axioms Transition.Band.Covers.row
