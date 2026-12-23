import Transition.RateCover
import Transition.RateApprox

namespace Transition.Band
noncomputable section
open P8Hardcore Real Finset Classical Filter
variable {V : Type} {n d : ℕ} {G : Graph n} {l : ℝ}

theorem bp_unit (hl : 0 ≤ l) (t : Fin d → ℝ) (h : ∀ i, t i ≤ 1) :
    0 ≤ bp l t ∧ bp l t ≤ 1 := by
  let a := l * ∏ i, (1-t i)
  have ha : 0 ≤ a := mul_nonneg hl (prod_nonneg (fun i _ => sub_nonneg.mpr (h i)))
  change 0 ≤ a/(1+a) ∧ a/(1+a) ≤ 1
  exact ⟨by positivity,(div_le_one (by positivity)).mpr (by linarith)⟩

theorem msg_unit (hl : 0 ≤ l) (N : V → Fin d → V) (s : V → Bool)
    (k : ℕ) (i p : V) : treeMsg N s l k i p ≤ 1 := by
  induction k generalizing i p with
  | zero => simp only [treeMsg]; split <;> norm_num
  | succ k ih =>
    rw [treeMsg]
    refine (bp_unit hl _ ?_).2
    intro j
    split
    · exact zero_le_one
    · exact ih _ _

theorem star_unit (hl : 0 ≤ l) (N : V → Fin d → V) (v : V) (s : V → Bool) (k : ℕ) :
    StarUnit (msgStar N v s l k) := by
  have hh (i : V) : 0 ≤ rootMsg N s l k i ∧ rootMsg N s l k i ≤ 1 :=
    bp_unit hl _ (fun _ => msg_unit hl _ _ _ _ _)
  exact ⟨hh _,fun _ => hh _⟩

theorem graph_unit (hl : 0 ≤ l) (s : Fin n → Bool) (k : ℕ) (i p : Fin n) :
    0 ≤ graphMsg G s l k i p ∧ graphMsg G s l k i p ≤ 1 := by
  induction k generalizing i p with
  | zero => simp only [graphMsg]; split <;> norm_num
  | succ k ih =>
    let a := l*∏ j ∈ univ.filter (G.Adj i), (1-(if j = p then 0 else graphMsg G s l k j i))
    have ha : 0 ≤ a := by
      apply mul_nonneg hl
      apply prod_nonneg
      intro j _
      apply sub_nonneg.mpr
      split
      · exact zero_le_one
      · exact (ih _ _).2
    rw [graphMsg]
    change 0 ≤ a/(1+a) ∧ a/(1+a) ≤ 1
    exact ⟨by positivity,(div_le_one (by positivity)).mpr (by linarith)⟩

def radius (N : V → Fin d → V) : ℕ → V → Finset V
  | 0, v => {v}
  | k+1, v => insert v (univ.biUnion (fun j => radius N k (N v j)))

theorem in_radius (N : V → Fin d → V) (k : ℕ) (v : V) (j : Fin d) :
    radius N k (N v j) ⊆ radius N (k+1) v := by
  intro i hi
  rw [radius]
  exact mem_insert_of_mem (mem_biUnion.mpr ⟨j,mem_univ _,hi⟩)

variable {N : V → Fin d → V} {s t : V → Bool} {v : V} {k : ℕ}

theorem msg_local (h : ∀ i ∈ radius N k v, s i = t i) (p : V) :
    treeMsg N s l k v p = treeMsg N t l k v p := by
  induction k generalizing v p with
  | zero => simp only [treeMsg,h v (by simp [radius])]
  | succ k ih =>
    rw [treeMsg,treeMsg]
    apply congrArg (bp l)
    funext j
    rw [ih (v:=N v j) (fun i hi => h i (in_radius N k v j hi)) v]

theorem root_local (h : ∀ i ∈ radius N (k+1) v, s i = t i) :
    rootMsg N s l k v = rootMsg N t l k v := by
  apply congrArg (bp l)
  funext j
  exact msg_local (fun i hi => h i (in_radius N k v j hi)) v

def supportStar (N : V → Fin d → V) (v : V) (k : ℕ) :=
  radius N (k+1) v ∪ univ.biUnion (fun j => radius N (k+1) (N v j))

theorem star_local (h : ∀ i ∈ supportStar N v k, s i = t i) :
    msgStar N v s l k = msgStar N v t l k := by
  apply Prod.ext
  · exact root_local (fun i hi => h i (mem_union_left _ hi))
  · funext j
    exact root_local (fun i hi => h i (mem_union_right _
      (mem_biUnion.mpr ⟨j,mem_univ _,hi⟩)))

def readSpin (S : Finset V) (s : V → Bool) : ↑S → Bool := fun i => s i

def fillSpin (S : Finset V) (t : ↑S → Bool) (i : V) := if h : i ∈ S then t ⟨i,h⟩ else false

def starFrom (N : V → Fin d → V) (v : V) (l : ℝ) (k : ℕ)
    (u : ↑(supportStar N v k) → Bool) :=
  msgStar N v (fillSpin _ u) l k

theorem star_read (N : V → Fin d → V) (v : V) (l : ℝ) (k : ℕ) (s : V → Bool) :
    starFrom N v l k (readSpin _ s) = msgStar N v s l k :=
  star_local (fun i hi => by simp [fillSpin,hi,readSpin])

end
end Transition.Band
#print axioms Transition.Band.star_read
#print axioms Transition.Band.graph_unit
